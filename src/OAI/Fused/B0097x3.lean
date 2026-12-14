-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0064
import OAI.Fused.B0079x1
import OAI.Fused.B0035a
import OAI.Fused.B0036

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarFace.PlanarFaceCertificate
section
/-!
# Local certificates for the face permutation of a planar map

Order the ports by vertex name and port number. Each port reports the least
port on its face cycle and the forward distance to that port. The local
successor equations force both reports. Counting one minimum per orbit
recovers the face count in the Euler test.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarFace

open Equiv Equiv.Perm
open HyperbolicObstruction.PictureSwitch

variable {D : Type*} [LinearOrder D] [Fintype D] (φ : Perm D)

/-- Ports visited on the face through `d`. -/
def orbit (d : D) : Finset D := Finset.univ.filter (φ.SameCycle d)

@[simp] theorem mem_orbit {d e : D} : e ∈ orbit φ d ↔ φ.SameCycle d e := by
  simp [orbit]

theorem orbit_congr {d e : D} (h : φ.SameCycle d e) : orbit φ d = orbit φ e := by
  ext a
  exact (mem_orbit φ).trans (Iff.trans ⟨h.symm.trans, h.trans⟩ (mem_orbit φ).symm)

theorem self_mem_orbit (d : D) : d ∈ orbit φ d := (mem_orbit φ).2 .rfl

/-- True least port on the directed face cycle. -/
def leastPort (d : D) : D := (orbit φ d).min' ⟨d, self_mem_orbit φ d⟩

theorem sameCycle_leastPort (d : D) : φ.SameCycle d (leastPort φ d) :=
  (mem_orbit φ).1 (Finset.min'_mem ..)

theorem leastPort_le {d e : D} (h : φ.SameCycle d e) : leastPort φ d ≤ e :=
  Finset.min'_le _ _ ((mem_orbit φ).2 h)

theorem leastPort_congr {d e : D} (h : φ.SameCycle d e) : leastPort φ d = leastPort φ e :=
  le_antisymm (leastPort_le φ (h.trans (sameCycle_leastPort φ e)))
    (leastPort_le φ (h.symm.trans (sameCycle_leastPort φ d)))

@[simp] theorem leastPort_apply (d : D) : leastPort φ (φ d) = leastPort φ d :=
  leastPort_congr φ SameCycle.rfl.apply_left

/-- The number of forward steps to the first visit to the least port. -/
def forwardDistance (d : D) : ℕ := Nat.find (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_hits (d : D) : (φ ^ forwardDistance φ d) d = leastPort φ d :=
  Nat.find_spec (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_le {d : D} {k : ℕ} (h : (φ ^ k) d = leastPort φ d) :
    forwardDistance φ d ≤ k := Nat.find_min' _ h

theorem forwardDistance_zero_iff {d : D} : forwardDistance φ d = 0 ↔ leastPort φ d = d := by
  constructor
  · intro h
    have hf := forwardDistance_hits φ d
    simpa [h] using hf.symm
  · intro h
    exact Nat.eq_zero_of_le_zero (forwardDistance_le φ (k := 0) (by simpa using h.symm))

theorem forwardDistance_succ {d : D} (h : leastPort φ d ≠ d) :
    forwardDistance φ d = forwardDistance φ (φ d) + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (forwardDistance_zero_iff φ).1 h)
  have hhit := forwardDistance_hits φ d
  rw [hk, pow_succ, mul_apply, ← leastPort_apply φ d] at hhit
  have h₁ := forwardDistance_le φ hhit
  have h₂ := forwardDistance_hits φ (φ d)
  rw [leastPort_apply, ← mul_apply, ← pow_succ] at h₂
  have h₃ := forwardDistance_le φ h₂
  omega

theorem forwardDistance_lt_card (d : D) : forwardDistance φ d < Fintype.card D := by
  have hcycle : φ.IsCycleOn (orbit φ d) := by
    constructor
    · refine ⟨fun x hx => (mem_orbit φ).2 ((mem_orbit φ).1 hx).apply_right,
        φ.injective.injOn, ?_⟩
      exact fun y hy => ⟨φ.symm y, (mem_orbit φ).2 ((mem_orbit φ).1 hy).symm_apply_right,
        φ.apply_symm_apply y⟩
    · exact fun _ hx _ hy => ((mem_orbit φ).1 hx).symm.trans ((mem_orbit φ).1 hy)
  have hm := (mem_orbit φ).2 (sameCycle_leastPort φ d)
  obtain ⟨k, hk, hhit⟩ := hcycle.exists_pow_eq (self_mem_orbit φ d) hm
  exact lt_of_le_of_lt (forwardDistance_le φ hhit) (hk.trans_le (Finset.card_le_univ _))

/-- The manuscript's local tests involve only the port and its face successor. -/
structure Valid (record : D → D × ℕ) : Prop where
  constant : ∀ d, (record (φ d)).1 = (record d).1
  lower : ∀ d, (record d).1 ≤ d
  zero : ∀ d, (record d).1 = d → (record d).2 = 0
  step : ∀ d, (record d).1 ≠ d → (record d).2 = (record (φ d)).2 + 1

/-- The true orbit minimum and first hitting distance pass the local checks. -/
theorem canonical_valid : Valid φ (fun d => (leastPort φ d, forwardDistance φ d)) :=
  ⟨leastPort_apply φ, fun _ => leastPort_le φ .rfl, fun _ => (forwardDistance_zero_iff φ).2,
    fun _ => forwardDistance_succ φ⟩

variable {φ} {record : D → D × ℕ}

omit [Fintype D] in
theorem Valid.constant_pow (h : Valid φ record) (d : D) (k : ℕ) :
    (record ((φ ^ k) d)).1 = (record d).1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, h.constant, ih]

omit [Fintype D] in
/-- Following the stated number of forward steps actually attains the claimed
minimum. -/
theorem Valid.hits (h : Valid φ record) (d : D) : (φ ^ (record d).2) d = (record d).1 := by
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, pow_zero, one_apply, hd]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, pow_succ, mul_apply, hrec, h.constant]

theorem Valid.eq_leastPort (h : Valid φ record) (d : D) : (record d).1 = leastPort φ d := by
  have hhit := h.hits d
  have hin : φ.SameCycle d (record d).1 := hhit ▸ SameCycle.rfl.pow_right
  refine le_antisymm ?_ (leastPort_le φ hin)
  rw [← forwardDistance_hits φ d, ← h.constant_pow d (forwardDistance φ d)]
  exact h.lower _

/-- The tests have exactly one accepted record at every port. -/
theorem Valid.eq_canonical (h : Valid φ record) (d : D) :
    record d = (leastPort φ d, forwardDistance φ d) := by
  refine Prod.ext (h.eq_leastPort d) ?_
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, (forwardDistance_zero_iff φ).2 ((h.eq_leastPort d).symm.trans hd)]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, forwardDistance_succ φ (fun h' => hd ((h.eq_leastPort d).trans h')), hrec]

variable (φ)

/-- Ports witnessing one face each. -/
def minima : Finset D := Finset.univ.filter fun d => leastPort φ d = d

@[simp] theorem mem_minima {d : D} : d ∈ minima φ ↔ leastPort φ d = d := by simp [minima]

/-- The least ports are in bijection with the cycles, including one-port cycles. -/
def classEquivMinima : Quotient (SameCycle.setoid φ) ≃ ↥(minima φ) where
  toFun := Quotient.lift (fun d => ⟨leastPort φ d,
    (mem_minima φ).2 (leastPort_congr φ (sameCycle_leastPort φ d).symm)⟩)
    (fun _ _ h => Subtype.ext (leastPort_congr φ h))
  invFun d := Quotient.mk _ d.val
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h d => exact Quotient.sound (sameCycle_leastPort φ d).symm
  right_inv d := Subtype.ext ((mem_minima φ).1 d.property)

theorem card_minima : ((minima φ).card : ℤ) = cycles φ := by
  rw [cycles_eq_card_classes]
  have h : (minima φ).card = Nat.card (VertexClasses φ) := by
    simpa only [Nat.card_eq_fintype_card (α := ↥(minima φ)), Fintype.card_coe] using
      (Nat.card_congr (classEquivMinima φ)).symm
  exact_mod_cast h

/-- The reported face count uses the single exterior face for an edgeless,
one-vertex connected map. -/
def faceCount (record : D → D × ℕ) : ℕ :=
  if Fintype.card D = 0 then 1 else (Finset.univ.filter fun d => (record d).1 = d).card

theorem faceCount_dartless [IsEmpty D] (record : D → D × ℕ) : faceCount record = 1 := by
  simp [faceCount]

variable {φ} in
theorem faceCount_eq_cycles [Nonempty D] (h : Valid φ record) :
    (faceCount record : ℤ) = cycles φ := by
  classical
  unfold faceCount
  simp only [Fintype.card_ne_zero, ↓reduceIte]
  have he : (Finset.univ.filter fun d => (record d).1 = d) = minima φ := by
    ext d
    simp [h.eq_leastPort]
  rw [he, card_minima]

omit [LinearOrder D] [Fintype D] in
/-- Cross each port to its partner before taking the cyclic successor at
that vertex. In the side-pairing API this is exactly the face permutation. -/
theorem crossThenSuccessor (M : PictureMap D) : M.vertex * M.edge = M.face := by
  rw [PictureMap.vertex, mul_assoc, M.edge_sq, mul_one]

/-- For a connected map with ports the local face count yields exactly the
combinatorial genus-zero Euler test on its oriented side pairing. -/
theorem euler_test_iff [Nonempty D] (M : PictureMap D)
    (hconn : Nat.card (Quotient M.components) = 1)
    (h : Valid (M.vertex * M.edge) record) :
    cycles M.vertex - (Fintype.card D : ℤ) / 2 + faceCount record = 2 ↔ M.GenusZero := by
  rw [crossThenSuccessor] at h
  rw [faceCount_eq_cycles h, PictureMap.GenusZero, hconn, PictureMap.euler]
  push_cast
  omega

/-- The connected map with no ports has one vertex and one face. -/
theorem euler_test_dartless [IsEmpty D] (record : D → D × ℕ) :
    (1 : ℤ) - (Fintype.card D : ℤ) / 2 + faceCount record = 2 := by
  simp [faceCount_dartless]

end PlanarFace

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarCertSize.PlanarCertificateSize
section
/-! # Size of the base fields in the map certificate

The base data at each vertex consist of its type, eight integers, and three
integers for each of its four port positions. The port positions beyond its
degree have fixed zero fields. Counting all possible padded records gives an
upper bound on the number of base labels even before the local tests run.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

open PlanarPatch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Degree counts ports, so each loop contributes twice. -/
theorem card_ports_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card (E × Bool) ≤ 4*N := by
  calc
    Fintype.card (E × Bool) = Fintype.card ((v : V) × G.Port v) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : E × Bool => G.vertex p.1 p.2)).symm
    _ = ∑ v, Fintype.card (G.Port v) := Fintype.card_sigma
    _ ≤ ∑ _ : V, 4 := Finset.sum_le_sum fun v _ => hdeg v
    _ ≤ 4*N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 4 hv

theorem card_edges_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card E ≤ 2*N := by
  have h := card_ports_le G hv hdeg
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  omega

omit [Fintype E] [DecidableEq V] in
/-- An accepted root-distance field is strictly less than the number of vertices. -/
theorem distance_lt_card {G : SimpleGraph V} {r : V} {d : V → ℕ}
    (hG : G.Connected) (hd : DistanceChecks G r d) (v : V) : d v < Fintype.card V := by
  obtain ⟨p,hp⟩ := hG.exists_isPath v r
  rw [hd.eq_dist]
  exact (G.dist_le p).trans_lt hp.length_lt

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The patch name is a vertex name or the fixed zero for unused fields. -/
theorem leastName_le (key : V ↪ ℕ) {N : ℕ} (hk : ∀ v, key v ≤ N) (P : Finset V) :
    leastName key P ≤ N := by
  by_cases hp : P.Nonempty
  · obtain ⟨v,hv⟩ := hp.exists_mem
    simpa [leastName, hp] using
      (Finset.min'_le (P.map key) (key v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)).trans (hk v)
  · simp [leastName, hp]

omit [Fintype V] [Fintype E] in
/-- Both integers in an accepted partition report are at most the vertex cap. -/
theorem patchRecord_le (key : V ↪ ℕ) (C : Finset V → Finset (Finset V))
    {N : ℕ} {R : Finset V} {rec : V → ℕ × ℕ} (hk : ∀ v, key v ≤ N)
    (hc : RecordsValid key C R N rec) {v : V} (hv : v ∈ R) :
    (rec v).1 ≤ N ∧ (rec v).2 ≤ N := by
  have hpos := (hc.1 v hv).1
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hcheck := hc.2 v hv t (by omega)
  obtain ⟨P, hP, hin⟩ := hcheck.1.mp ht
  exact ⟨(hc.1 v hv).2, (hcheck.2 P hP hin).trans_le (leastName_le key hk P)⟩

/-- Each face's forward-distance field is bounded by the number of darts.
This includes faces traversing repeated vertices. -/
theorem faceDistance_le (G : PortGraph V E) [LinearOrder (E × Bool)]
    {N : ℕ} (hv : Fintype.card V ≤ N) (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4)
    (φ : Equiv.Perm (E × Bool)) {record : E × Bool → (E × Bool) × ℕ}
    (hc : PlanarFace.Valid φ record) (p : E × Bool) : (record p).2 ≤ 4*N := by
  rw [hc.eq_canonical]
  exact (PlanarFace.forwardDistance_lt_card φ p).le.trans (card_ports_le G hv hdeg)

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The port's recorded minimum is itself a real dart. Its coordinates in
a valid naming therefore satisfy the same cap as every vertex and port name. -/
theorem leastPort_coordinates_le (G : PortGraph V E) (key : V ↪ ℕ) {N : ℕ}
    (hk : ∀ v, key v ≤ N) (number : (v : V) → G.Port v → Fin 4) (p : E × Bool) :
    key (G.vertex p.1 p.2) ≤ N ∧ (number _ ⟨p,rfl⟩).val + 1 ≤ 4 :=
  ⟨hk _, (number _ _).isLt⟩

/-- Scalar fields at a vertex, including the parent port with zero at the root. -/
inductive VertexField
  | distance | parentPort | subtreeSize | preorderName | subtreeEdges | subtreeFaces
  | removalRound | patchName
  deriving DecidableEq

instance : Fintype VertexField :=
  Fintype.ofList [.distance, .parentPort, .subtreeSize, .preorderName,
    .subtreeEdges, .subtreeFaces, .removalRound, .patchName] (by intro f; cases f <;> simp)

/-- Fields attached to each of the four port positions. -/
inductive PortField
  | minimumVertex | minimumPort | forwardDistance
  deriving DecidableEq

instance : Fintype PortField :=
  Fintype.ofList [.minimumVertex, .minimumPort, .forwardDistance] (by intro f; cases f <;> simp)

/-- Root flag, port directions in order (with an unused code), and the
bounded numerical fields. -/
abbrev BaseAlphabet (N : ℕ) :=
  Bool × (Fin 4 → Option Bool) × (VertexField ⊕ (Fin 4 × PortField) → Fin (4*N+1))

theorem baseAlphabet_card (N : ℕ) : Fintype.card (BaseAlphabet N) = 162 * (4*N+1)^20 := by
  have hV : Fintype.card VertexField = 8 := by decide
  have hP : Fintype.card PortField = 3 := by decide
  simp [BaseAlphabet, Fintype.card_sum, hV, hP, ← Nat.mul_assoc]

/-- The polynomial alphabet bound for one base label. It can be composed with
the constant number of entries in the bounded port-walk view. -/
theorem baseAlphabet_card_le {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := by
  have h2 : 2 ≤ 2*N := by omega
  have hconst : 162 ≤ (2*N)^8 := (by decide : 162 ≤ 2^8).trans (Nat.pow_le_pow_left h2 8)
  have h4 : 4 ≤ (2*N)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2)
  have hfield : 4*N+1 ≤ (2*N)^3 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (2*N) h4]
  rw [baseAlphabet_card]
  calc
    162 * (4*N+1)^20 ≤ (2*N)^8 * ((2*N)^3)^20 := Nat.mul_le_mul hconst (Nat.pow_le_pow_left hfield 20)
    _ = (2*N)^68 := by rw [← pow_mul, ← pow_add]

/-- A fixed-width binary encoding of the base label needs at most
`68 * ⌈log₂(2N)⌉` bits. -/
theorem baseAlphabet_bits {N : ℕ} (hN : 1 ≤ N) :
    Nat.clog 2 (Fintype.card (BaseAlphabet N)) ≤ 68 * Nat.clog 2 (2*N) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  calc
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := baseAlphabet_card_le hN
    _ ≤ (2 ^ Nat.clog 2 (2*N))^68 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm 68]

/-- The certificate including every walked-to base label and arrival port
out to radius `2K+2` admits a fixed-width binary encoding. -/
theorem exists_full_view_encoding {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Nonempty (PortGraph.PortView (BaseAlphabet N) (2*K+2) ↪
      (Fin ((80 * 5^(2*K+2)) * Nat.clog 2 (2*N)) → Bool)) :=
  PortGraph.PortView.exists_bitEncoding (2*K+2) hN (baseAlphabet_card_le hN)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI
end
