-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0111
import OAI.Fused.B0011
import OAI.Fused.B0008

-- SOURCE OAI.Geometry.HyperbolicGroups.MetricHexagon
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}

/-- Central log comparison is equality for every pair of hexagon vertices.
This proves the exact flatness used by the obstruction without assuming a
flat-sector theorem or treating the tangent cone as a vector space. -/
theorem log_dist (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z i))
      (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z j)) = dist (z i) (z j) := by
  let c := CATZero.mid h (z 0) (z 3)
  let T := TangentCone.coneData h c
  let L := TangentCone.log h c
  obtain ⟨hd, hc⟩ := D.rigidity h
  have hr (k : Fin 6) : dist c (z k) ^ 2 = 3 / 4 := D.radius h k
  have hop : T.Opposite (L (z j)) (L (z (j + 3))) := by
    have hh := TangentCone.opposite_mid_logs h (z j) (z (j + 3))
    rw [hc j] at hh
    exact hh
  have hupper := T.opposite_pairing (TangentCone.catZero h c) hop (L (z i))
  rw [T.pairing_comm (L (z j)), T.pairing_comm (L (z (j + 3)))] at hupper
  have hl := TangentCone.pairing_log_ge h c (z i) (z j)
  have hl' := TangentCone.pairing_log_ge h c (z i) (z (j + 3))
  have hsum : dist (z i) (z j) ^ 2 + dist (z i) (z (j + 3)) ^ 2 = 3 := by
    rw [hd, hd]
    exact_mod_cast hexDistSq_opposite_sum i j
  rw [hr i, hr j] at hl
  rw [hr i, hr (j + 3)] at hl'
  change (3 / 4 + 3 / 4 - dist (z i) (z j) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z j)) at hl
  change (3 / 4 + 3 / 4 - dist (z i) (z (j + 3)) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z (j + 3))) at hl'
  have hp : T.pairing (L (z i)) (L (z j)) =
      (3 / 2 - dist (z i) (z j) ^ 2) / 2 := by linarith
  have hn (k : Fin 6) : T.normSq (L (z k)) = 3 / 4 := by
    exact (TangentCone.normSq_log h c (z k)).trans (hr k)
  unfold ConeData.pairing at hp
  rw [hn i, hn j] at hp
  change dist (L (z i)) (L (z j)) = dist (z i) (z j)
  nlinarith [dist_nonneg (x := L (z i)) (y := L (z j)), dist_nonneg (x := z i) (y := z j)]

/-- Every central midpoint comparison in the core hexagon is an equality. -/
theorem central_mid (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (CATZero.mid h (z 0) (z 3)) (CATZero.mid h (z i) (z j)) ^ 2 =
      3 / 4 - (hexDistSq i j : ℝ) / 4 := by
  have he := TangentCone.cn_eq_of_log_dist h (CATZero.mid h (z 0) (z 3)) (z i) (z j)
    (D.log_dist h i j) (t := 1 / 2) (by norm_num)
  rw [D.radius h i, D.radius h j, (D.rigidity h).1 i j] at he
  change dist _ (CATZero.mid h (z i) (z j)) ^ 2 = _ at he
  linarith

end MetricHexagon
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators

/-- Points A,B,C,D followed by the three remaining nonzero vectors. -/
def vector : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1]]

/-- Lines are the kernels of the seven nonzero linear functionals. -/
def Incident (i l : Fin 7) : Prop := ∑ j, vector i j * vector l j = 0

instance (i l : Fin 7) : Decidable (Incident i l) := inferInstanceAs (Decidable (_ = _))

/-- X representatives occupy 0,...,6 and the four Y representatives 7,...,10. -/
def pointOfRepresentative (r : Fin 11) : Fin 7 :=
  if h : r.val < 7 then ⟨r.val, h⟩ else ⟨r.val - 7, by omega⟩

end IncidenceTemplate
namespace CoreGeometry
open IncidenceTemplate
abbrev Vertex := Fin 11 ⊕ Fin 7
instance : DecidableEq Vertex := instDecidableEqSum

def Adjacent : Vertex → Vertex → Prop
  | .inl r, .inr l => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | .inr l, .inl r => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | _, _ => False
instance (v w : Vertex) : Decidable (Adjacent v w) := by
  cases v <;> cases w <;> unfold Adjacent <;> infer_instance

def Opposite : Vertex → Vertex → Prop
  | .inl r, .inr l => ¬Incident (pointOfRepresentative r) l
  | .inr l, .inl r => ¬Incident (pointOfRepresentative r) l
  | _, _ => False
instance (v w : Vertex) : Decidable (Opposite v w) := by
  cases v <;> cases w <;> unfold Opposite <;> infer_instance

structure HexagonCode where
  a : Fin 11
  ab : Fin 7
  b : Fin 11
  bc : Fin 7
  c : Fin 11
  ca : Fin 7

def HexagonCode.vertices (H : HexagonCode) : Fin 6 → Vertex :=
  ![.inl H.a, .inr H.ab, .inl H.b, .inr H.bc, .inl H.c, .inr H.ca]

def Valid (H : HexagonCode) : Prop :=
  (∀ i : Fin 6, Adjacent (H.vertices i) (H.vertices (i+1))) ∧
  (∀ i : Fin 6, H.vertices i ≠ H.vertices (i+2)) ∧
  (∀ i : Fin 6, Opposite (H.vertices i) (H.vertices (i+3)))
instance (H : HexagonCode) : Decidable (Valid H) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def centerPair : Fin 44 → Fin 11 × Fin 7 :=
  ![(0,0), (1,1), (1,6), (2,2), (2,6), (2,5), (3,2), (3,0), (3,1), (4,1), (4,0), (4,6), (4,5), (5,2), (5,0), (5,4), (5,6), (6,2), (6,1), (6,5), (6,4), (7,0), (7,5), (7,4), (7,3), (8,1), (8,6), (8,4), (8,3), (9,2), (9,6), (9,5), (9,3), (10,2), (10,0), (10,1), (10,3), (0,5), (0,4), (0,3), (1,4), (1,3), (2,3), (3,3)]

def centerParent : Fin 44 → Fin 44 :=
  ![0, 0, 0, 0, 0, 1, 2, 2, 4, 3, 3, 6, 6, 1, 1, 5, 8, 0, 0, 2, 4, 1, 2, 4, 9, 0, 0, 5, 12, 0, 0, 1, 9, 2, 2, 16, 16, 2, 4, 9, 5, 12, 9, 12]

def centerHex : Fin 44 → HexagonCode :=
  ![⟨0, 2, 1, 0, 2, 1⟩, ⟨1, 2, 0, 1, 2, 0⟩, ⟨1, 2, 0, 6, 6, 0⟩, ⟨2, 1, 0, 2, 1, 0⟩, ⟨2, 1, 0, 6, 6, 0⟩, ⟨2, 0, 1, 5, 5, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩, ⟨3, 5, 1, 0, 6, 6⟩, ⟨3, 4, 2, 1, 0, 6⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 0, 1, 2⟩, ⟨4, 4, 3, 6, 0, 2⟩, ⟨4, 4, 3, 5, 1, 2⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨5, 5, 1, 0, 2, 1⟩, ⟨5, 1, 2, 4, 3, 5⟩, ⟨5, 5, 3, 6, 0, 1⟩, ⟨6, 6, 0, 2, 1, 0⟩, ⟨6, 6, 0, 1, 2, 0⟩, ⟨6, 0, 1, 5, 3, 6⟩, ⟨6, 0, 2, 4, 3, 6⟩, ⟨7, 2, 1, 0, 2, 1⟩, ⟨7, 2, 1, 5, 3, 6⟩, ⟨7, 1, 2, 4, 3, 6⟩, ⟨7, 2, 4, 3, 5, 1⟩, ⟨8, 2, 0, 1, 2, 0⟩, ⟨8, 2, 0, 6, 6, 0⟩, ⟨8, 0, 2, 4, 3, 5⟩, ⟨8, 2, 4, 3, 5, 5⟩, ⟨9, 1, 0, 2, 1, 0⟩, ⟨9, 1, 0, 6, 6, 0⟩, ⟨9, 0, 1, 5, 5, 1⟩, ⟨9, 4, 4, 3, 5, 1⟩, ⟨10, 5, 1, 2, 0, 6⟩, ⟨10, 5, 1, 0, 6, 6⟩, ⟨10, 5, 5, 1, 0, 6⟩, ⟨10, 5, 5, 3, 6, 6⟩, ⟨0, 2, 1, 5, 3, 6⟩, ⟨0, 1, 2, 4, 3, 6⟩, ⟨0, 2, 4, 3, 5, 1⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨1, 2, 4, 3, 5, 5⟩, ⟨2, 4, 4, 3, 5, 1⟩, ⟨3, 4, 4, 3, 5, 5⟩]

def pointIndex : Fin 11 → Fin 44 :=
  ![0, 1, 3, 6, 9, 13, 17, 21, 25, 29, 33]

def lineIndex : Fin 7 → Fin 44 :=
  ![0, 1, 3, 24, 15, 5, 2]

def lineHex : Fin 7 → Fin 7 → HexagonCode :=
  ![![⟨0, 2, 1, 0, 2, 1⟩, ⟨2, 0, 1, 2, 0, 1⟩, ⟨1, 0, 2, 1, 0, 2⟩, ⟨6, 0, 1, 2, 4, 3⟩, ⟨2, 0, 1, 5, 3, 4⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨6, 0, 1, 2, 0, 6⟩], ![⟨2, 1, 0, 2, 1, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 1, 2, 0, 1, 2⟩, ⟨5, 1, 0, 2, 4, 3⟩, ⟨2, 1, 0, 6, 3, 4⟩, ⟨5, 1, 0, 2, 1, 5⟩, ⟨0, 1, 2, 4, 3, 6⟩], ![⟨1, 2, 0, 1, 2, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 2, 0, 1, 5, 3⟩, ⟨4, 2, 0, 1, 2, 4⟩, ⟨1, 2, 0, 6, 3, 5⟩, ⟨0, 2, 1, 5, 3, 6⟩], ![⟨6, 3, 4, 2, 1, 0⟩, ⟨5, 3, 4, 2, 0, 1⟩, ⟨4, 3, 5, 1, 0, 2⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 3, 5, 1, 2, 4⟩, ⟨5, 3, 4, 2, 1, 5⟩, ⟨6, 3, 4, 2, 0, 6⟩], ![⟨2, 4, 3, 5, 1, 0⟩, ⟨2, 4, 3, 6, 0, 1⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 1, 5, 3⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 4, 2, 0, 1, 5⟩, ⟨3, 4, 2, 1, 0, 6⟩], ![⟨1, 5, 3, 4, 2, 0⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨1, 5, 3, 6, 0, 2⟩, ⟨5, 5, 1, 2, 4, 3⟩, ⟨3, 5, 1, 0, 2, 4⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩], ![⟨6, 6, 0, 2, 1, 0⟩, ⟨0, 6, 3, 4, 2, 1⟩, ⟨0, 6, 3, 5, 1, 2⟩, ⟨6, 6, 0, 2, 4, 3⟩, ⟨3, 6, 0, 1, 2, 4⟩, ⟨3, 6, 0, 2, 1, 5⟩, ⟨0, 2, 1, 0, 2, 1⟩]]


lemma centerHex_valid (n : Fin 44) : Valid (centerHex n) := by
  fin_cases n <;> decide

lemma centerHex_pair (n : Fin 44) :
    (centerHex n).a = (centerPair n).1 ∧ (centerHex n).bc = (centerPair n).2 := by
  fin_cases n <;> decide

lemma centerHex_parent (n : Fin 44) (hn : n ≠ 0) :
    centerParent n < n ∧ (centerHex n).b = (centerPair (centerParent n)).1 ∧
      (centerHex n).ca = (centerPair (centerParent n)).2 := by
  fin_cases n <;> first | contradiction | decide

lemma centerPair_complete : ∀ r l, ¬Incident (pointOfRepresentative r) l →
    ∃ n : Fin 44, centerPair n = (r,l) := by
  decide

lemma pointIndex_correct : ∀ r, (centerPair (pointIndex r)).1 = r := by decide
lemma lineIndex_correct : ∀ l, (centerPair (lineIndex l)).2 = l := by decide

lemma lineHex_valid (l m : Fin 7) (hne : l ≠ m) : Valid (lineHex l m) := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

lemma lineHex_coordinates (l m : Fin 7) (hne : l ≠ m) :
    (lineHex l m).ab = l ∧ (lineHex l m).ca = m := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

end CoreGeometry
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- Membership of an (unoriented) core edge in the fan over `i`. Adjacency is
imposed separately. The exceptional loose edge belongs to no fan. -/
def InFan (i : Fin 7) : Vertex → Vertex → Prop
  | .inl r, .inr l => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | .inr l, .inl r => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | _, _ => False

instance (i : Fin 7) (a b : Vertex) : Decidable (InFan i a b) := by
  cases a <;> cases b <;> unfold InFan <;> infer_instance

lemma Adjacent.symm {a b : Vertex} (hab : Adjacent a b) : Adjacent b a := by
  cases a <;> cases b <;> exact hab

lemma Opposite.symm {a b : Vertex} (hab : Opposite a b) : Opposite b a := by
  cases a <;> cases b <;> exact hab

lemma Adjacent.not_opposite {a b : Vertex} (hab : Adjacent a b) : ¬ Opposite a b := by
  cases a <;> cases b <;> simp_all [Adjacent, Opposite]

/-- The three-edge fan quota, expressed without choosing an orientation for
its fields. With distinct successive fields this says at most two per fan. -/
def ThreeQuota (a b c d : Vertex) : Prop :=
  ∀ i, ¬ (InFan i a b ∧ InFan i b c ∧ InFan i c d)

instance (a b c d : Vertex) : Decidable (ThreeQuota a b c d) :=
  inferInstanceAs (Decidable (∀ _i, ¬ (_ ∧ _ ∧ _)))

lemma threeQuota_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : ThreeQuota a b c d := by
  intro i hi
  rcases hi with ⟨hi₁, hi₂, hi₃⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Adjacent, Opposite, InFan]

/-- Exactly the core path distances in Proposition `configuration` (i).
The third condition uses distinct fields and the actual fan quota; the
exceptional loose edge is not charged to the D fan. -/
structure MetricCore {X : Type*} [MetricSpace X] (z : Vertex → X) : Prop where
  side : ∀ a b, Adjacent a b → dist (z a) (z b) ^ 2 = 1
  twoStep : ∀ a b c, Adjacent a b → Adjacent b c → a ≠ c →
    dist (z a) (z c) ^ 2 = 2
  threeStep : ∀ a b c d, Adjacent a b → Adjacent b c → Adjacent c d →
    a ≠ c → b ≠ d → ThreeQuota a b c d → 3 ≤ dist (z a) (z d) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)
include D

theorem three_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : 3 ≤ dist (z a) (z d) ^ 2 := by
  apply D.threeStep a b c d hab hbc hcd
  · intro he
    subst c
    exact hcd.not_opposite had
  · intro he
    subst d
    exact hab.not_opposite had
  · exact threeQuota_of_opposite hab hbc hcd had

theorem hexagon (H : HexagonCode) (hH : Valid H) : MetricHexagon (z ∘ H.vertices) := by
  constructor
  · intro i
    exact D.side _ _ (hH.1 i)
  · intro i
    apply D.twoStep _ (H.vertices (i + 1)) _ (hH.1 i)
    · simpa [add_assoc] using hH.1 (i + 1)
    · exact hH.2.1 i
  · intro i
    apply D.three_of_opposite (hH.1 i)
    · exact hH.1 (i + 1)
    · convert hH.1 (i + 2) using 1 <;> fin_cases i <;> rfl
    · exact hH.2.2 i

/-- A fixed actual opposite pair defines the common center. -/
def center (h : CATZero X) : X := CATZero.mid h (z (.inl 0)) (z (.inr 0))

theorem centerPairs (h : CATZero X) (n : Fin 44) :
    CATZero.mid h (z (.inl (centerPair n).1)) (z (.inr (centerPair n).2)) =
      center (z := z) h := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · obtain ⟨hlt, ha, hb⟩ := centerHex_parent n hn
      have hh := ((D.hexagon (centerHex n) (centerHex_valid n)).rigidity h).2 (2 : Fin 6)
      change CATZero.mid h (z (.inl (centerHex n).b)) (z (.inr (centerHex n).ca)) =
        CATZero.mid h (z (.inl (centerHex n).a)) (z (.inr (centerHex n).bc)) at hh
      rw [ha, hb, (centerHex_pair n).1, (centerHex_pair n).2] at hh
      exact hh.symm.trans (ih (centerParent n) hlt)

theorem hexagon_center (h : CATZero X) (H : HexagonCode) (hH : Valid H) :
    CATZero.mid h (z (H.vertices 0)) (z (H.vertices 3)) = center (z := z) h := by
  have ho := hH.2.2 (0 : Fin 6)
  change ¬ Incident (pointOfRepresentative H.a) H.bc at ho
  obtain ⟨n, hn⟩ := centerPair_complete H.a H.bc ho
  have he := D.centerPairs h n
  rw [hn] at he
  exact he

theorem radius_point (h : CATZero X) (r : Fin 11) :
    dist (center (z := z) h) (z (.inl r)) ^ 2 = 3 / 4 := by
  let H := centerHex (pointIndex r)
  have he := (D.hexagon H (centerHex_valid _)).radius h (0 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inl (centerHex (pointIndex r)).a)) ^ 2 = _ at he
  rw [(centerHex_pair _).1, pointIndex_correct] at he
  exact he

theorem radius_line (h : CATZero X) (l : Fin 7) :
    dist (center (z := z) h) (z (.inr l)) ^ 2 = 3 / 4 := by
  let H := centerHex (lineIndex l)
  have he := (D.hexagon H (centerHex_valid _)).radius h (3 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inr (centerHex (lineIndex l)).bc)) ^ 2 = _ at he
  rw [(centerHex_pair _).2, lineIndex_correct] at he
  exact he

theorem line_dist (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (z (.inr l)) (z (.inr m)) ^ 2 = 2 := by
  have he := ((D.hexagon (lineHex l m) (lineHex_valid l m hne)).rigidity h).1
    (1 : Fin 6) (5 : Fin 6)
  change dist (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca)) ^ 2 = (2 : ℕ) at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  exact_mod_cast he

theorem line_flat (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (center (z := z) h) (CATZero.mid h (z (.inr l)) (z (.inr m))) ^ 2 = 1 / 4 := by
  let H := lineHex l m
  have he := (D.hexagon H (lineHex_valid l m hne)).central_mid h (1 : Fin 6) (5 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (lineHex_valid l m hne)] at he
  change dist (center (z := z) h)
    (CATZero.mid h (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca))) ^ 2 =
      3 / 4 - (2 : ℕ) / 4 at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  norm_num at he ⊢
  exact he

end MetricCore
end CoreGeometry
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry

def xRep : Fin 4 → Fin 11 := ![0,1,2,3]
def yRep : Fin 4 → Fin 11 := ![7,8,9,10]
/-- AB, AC, AD, BC, BD, CD in the fixed linear-functional indexing. -/
def sixLine : Fin 6 → Fin 7 := ![2,1,6,0,5,4]

lemma sixLine_injective : Function.Injective sixLine := by decide
lemma xy_distinct (i : Fin 4) : xRep i ≠ yRep i := by fin_cases i <;> decide
lemma fullLines_x (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (xRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide
lemma fullLines_y (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (yRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide

/-- The three-field, two-fractional-geodesic inequality in the source's
configuration proposition, at the exceptional missing incidence. -/
def ExceptionalTest {X : Type*} [MetricSpace X] (h : CATZero X) (z : Vertex → X) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    t ^ 2 * (1 / 2 + 1) ≤
      dist (CATZero.segment h (z (.inr 4)) (CATZero.mid h (z (.inl 2)) (z (.inl 9))) t)
        (CATZero.segment h (z (.inr 4)) (z (.inl 3)) t) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)

/-- Assemble the source's actual graph configuration, rather than assuming
common centers or tangent-cone distances, into the proved obstruction. -/
def toObstruction (h : CATZero X) (he : ExceptionalTest h z) : FiniteObstructionData h where
  c := center (z := z) h
  x := fun i => z (.inl (xRep i))
  y := fun i => z (.inl (yRep i))
  line := fun i => z (.inr (sixLine i))
  radiusX := fun i => D.radius_point h (xRep i)
  radiusY := fun i => D.radius_point h (yRep i)
  radiusLine := fun i => D.radius_line h (sixLine i)
  lineDist := fun a b hab => D.line_dist h _ _ (sixLine_injective.ne hab)
  lineFlat := fun a b hab => D.line_flat h _ _ (sixLine_injective.ne hab)
  square := by
    intro i a b ha hb hab
    constructor
    · exact D.side _ _ (fullLines_x i a ha)
    · exact D.side _ _ (fullLines_y i a ha).symm
    · exact D.side _ _ (fullLines_y i b hb)
    · exact D.side _ _ (fullLines_x i b hb).symm
    · exact D.twoStep _ _ _ (fullLines_x i a ha) (fullLines_y i a ha).symm
        (by simpa only [ne_eq, Sum.inl.injEq] using xy_distinct i)
    · exact D.line_dist h _ _ (sixLine_injective.ne hab)
  twoStepX := D.twoStep (.inl 2) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  twoStepY := D.twoStep (.inl 9) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  loose := D.side (.inr 4) (.inl 3) (by decide)
  missing := D.threeStep (.inl 10) (.inr 6) (.inl 3) (.inr 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  fractional := he

include D

/-- No CAT(0) space contains the exact limiting core configuration of
Proposition `configuration`, including its exceptional fractional test. -/
theorem impossible (h : CATZero X) (he : ExceptionalTest h z) : False :=
  no_finite_obstruction h (D.toObstruction h he)

end MetricCore
end CoreGeometry
end HyperbolicObstruction


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h

theorem catZero : CATZero (Space r hr X) := by
  intro x y
  refine ⟨fun t => ⟨CATZero.segment h x.val y.val t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).1
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).2.1
  · intro s hs t ht
    change r * dist (CATZero.segment h x.val y.val s) (CATZero.segment h x.val y.val t) =
      |s - t| * (r * dist x.val y.val)
    rw [CATZero.segment_dist h _ _ hs ht]
    ring
  · intro z t ht
    have hi := mul_le_mul_of_nonneg_left (CATZero.segment_cn h x.val y.val z.val ht)
      (sq_nonneg r)
    simp only [dist_eq]
    nlinarith only [hi]

lemma val_segment (x y : Space r hr X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (CATZero.segment (catZero h) x y t).val = CATZero.segment h x.val y.val t := by
  let z : Space r hr X := ⟨CATZero.segment h x.val y.val t⟩
  have he : z = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · change r * dist x.val (CATZero.segment h x.val y.val t) = t * (r * dist x.val y.val)
      rw [CATZero.segment_left h _ _ ht]
      ring
    · change r * dist (CATZero.segment h x.val y.val t) y.val = (1 - t) * (r * dist x.val y.val)
      rw [CATZero.segment_right h _ _ ht]
      ring
  exact congrArg Space.val he.symm

end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MetricProduct
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction

namespace MetricProduct
universe u v
variable {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, MetricSpace (X i)]

lemma dist_sq (x y : PiLp 2 X) : dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  have he : dist x y = Real.sqrt (∑ i, dist (x i) (y i) ^ 2) := by
    rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]
  rw [he, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

variable (h : ∀ i, CATZero (X i))

def segment (x y : PiLp 2 X) (t : ℝ) : PiLp 2 X :=
  WithLp.toLp 2 (fun i => CATZero.segment (h i) (x i) (y i) t)

omit [Fintype ι] in
lemma segment_apply (x y : PiLp 2 X) (t : ℝ) (i : ι) :
    segment h x y t i = CATZero.segment (h i) (x i) (y i) t := rfl

omit [Fintype ι] in
lemma segment_zero (x y : PiLp 2 X) : segment h x y 0 = x := by
  ext i
  exact (CATZero.segment_spec (h i) _ _).1

omit [Fintype ι] in
lemma segment_one (x y : PiLp 2 X) : segment h x y 1 = y := by
  ext i
  exact (CATZero.segment_spec (h i) _ _).2.1

lemma segment_dist (x y : PiLp 2 X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y s) (segment h x y t) = |s - t| * dist x y := by
  have he : dist (segment h x y s) (segment h x y t) ^ 2 =
      (|s - t| * dist x y) ^ 2 := by
    rw [dist_sq, mul_pow, dist_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [segment_apply, segment_apply, CATZero.segment_dist (h i) _ _ hs ht, mul_pow]
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp he

lemma segment_cn (x y z : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  simp only [dist_sq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => CATZero.segment_cn (h i) _ _ _ ht

include h
/-- Finite L2 products preserve CAT(0), by summing the coordinate CN comparisons. -/
theorem catZero : CATZero (PiLp 2 X) := by
  intro x y
  exact ⟨segment h x y, ⟨segment_zero h x y, segment_one h x y,
    fun _ hs _ ht => segment_dist h x y hs ht⟩, fun z _ ht => segment_cn h x y z ht⟩

lemma apply_segment (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    CATZero.segment (catZero h) x y t i = CATZero.segment (h i) (x i) (y i) t := by
  have he : segment h x y t = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · have hh := segment_dist h x y (s := 0) (by norm_num) ht
      rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at hh
      exact hh
    · have hh := segment_dist h x y ht (t := 1) (by norm_num)
      rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hh
      simpa only [neg_sub] using hh
  exact congrArg (fun z : PiLp 2 X => z i) he.symm

end MetricProduct
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace MeanProduct
open scoped BigOperators
universe u v
variable (ι : Type u) [Fintype ι] [Nonempty ι]

def factor : ℝ := 1 / Real.sqrt (Fintype.card ι)

lemma factor_pos : 0 < factor ι := by
  unfold factor
  positivity

lemma factor_sq : factor ι ^ 2 = 1 / (Fintype.card ι : ℝ) := by
  rw [factor, div_pow, Real.sq_sqrt (by positivity), one_pow]

variable (X : ι → Type v) [∀ i, MetricSpace (X i)]

abbrev Space := MetricScale.Space (factor ι) (factor_pos ι) (PiLp 2 X)

def ofFn (x : ∀ i, X i) : Space ι X := ⟨WithLp.toLp 2 x⟩

variable {ι X}

def apply (x : Space ι X) (i : ι) : X i := x.val i

omit [∀ index, MetricSpace (X index)] in
lemma ofFn_apply (x : ∀ i, X i) (i : ι) : apply (ofFn ι X x) i = x i := rfl

lemma dist_sq (x y : Space ι X) : dist x y ^ 2 = 𝔼 i, dist (apply x i) (apply y i) ^ 2 := by
  rw [MetricScale.dist_eq, mul_pow, factor_sq, MetricProduct.dist_sq,
    Fintype.expect_eq_sum_div_card]
  exact one_div_mul_eq_div _ _

lemma dist_le_of_forall (x y : Space ι X) {R : ℝ} (hR : 0 ≤ R)
    (hxy : ∀ i, dist (apply x i) (apply y i) ≤ R) : dist x y ≤ R := by
  have he : dist x y ^ 2 ≤ R ^ 2 := by
    rw [dist_sq]
    calc
      _ ≤ 𝔼 i : ι, R ^ 2 := Finset.expect_le_expect fun i _ =>
        (sq_le_sq₀ dist_nonneg hR).mpr (hxy i)
      _ = _ := Fintype.expect_const _
  exact (sq_le_sq₀ dist_nonneg hR).mp he

variable (h : ∀ i, CATZero (X i))
include h

theorem catZero : CATZero (Space ι X) :=
  MetricScale.catZero (MetricProduct.catZero h)

lemma apply_segment (x y : Space ι X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    apply (CATZero.segment (catZero h) x y t) i =
      CATZero.segment (h i) (apply x i) (apply y i) t := by
  unfold apply
  rw [MetricScale.val_segment (MetricProduct.catZero h) x y ht,
    MetricProduct.apply_segment h _ _ ht]

end MeanProduct
end HyperbolicObstruction


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace MetricLimit
universe u
variable (U : Ultrafilter ℕ) (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (o : ∀ n, X n)

/-- Uniformly bounded pointed sections of the actual varying action spaces. -/
@[ext] structure Bounded (U : Ultrafilter ℕ) (X : ℕ → Type u)
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  val : ∀ n, X n
  bound : ∃ R : ℝ, ∀ n, dist (o n) (val n) ≤ R

variable {U X o}

lemma bounded_dist (x y : Bounded U X o) :
    ∃ R : ℝ, ∀ n, dist (x.val n) (y.val n) ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := x.bound
  obtain ⟨S, hS⟩ := y.bound
  exact ⟨R + S, fun n => ⟨dist_nonneg, (dist_triangle (x.val n) (o n) (y.val n)).trans
    (by rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))⟩⟩

/-- Real ultrafilter distance; boundedness proves convergence rather than
assuming existence of a limiting metric. -/
def preDist (x y : Bounded U X o) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => dist (x.val n) (y.val n))

lemma tendsto_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) (U : Filter ℕ) (𝓝 (preDist x y)) := by
  obtain ⟨R, hR⟩ := bounded_dist x y
  have hh := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun n => dist (x.val n) (y.val n)))
    (show Set.Icc (0 : ℝ) R ∈ U.map (fun n => dist (x.val n) (y.val n)) from
      by
        change ∀ᶠ n in (U : Filter ℕ), dist (x.val n) (y.val n) ∈ Set.Icc (0 : ℝ) R
        exact Filter.Eventually.of_forall hR)
  obtain ⟨a, ha, ht⟩ := hh
  exact tendsto_nhds_limUnder ⟨a, ht⟩

instance : PseudoMetricSpace (Bounded U X o) where
  dist := preDist
  dist_self x := by
    exact tendsto_nhds_unique (tendsto_dist x x) (by simpa only [dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_dist x z)
    ((tendsto_dist x y).add (tendsto_dist y z))
    (Filter.Eventually.of_forall fun n => dist_triangle (x.val n) (y.val n) (z.val n))

/-- The separated metric ultralimit. Completeness is not needed for the finite
obstruction; all segment and CN comparisons are established below. -/
abbrev Space := SeparationQuotient (Bounded U X o)

def point (x : Bounded U X o) : Space (U := U) (X := X) (o := o) := SeparationQuotient.mk x

lemma tendsto_point_dist (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n)) U (𝓝 (dist (point x) (point y))) :=
  tendsto_dist x y

variable (h : ∀ n, CATZero (X n))

/-- Coordinate segments are clamped outside the parameter interval, so the
boundedness obligation never relies on the arbitrary extension of a segment. -/
def segment (x y : Bounded U X o) (t : ℝ) : Bounded U X o :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n => CATZero.segment (h n) (x.val n) (y.val n) t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := y.bound
      refine ⟨2 * R + S, fun n => ?_⟩
      have hd : dist (x.val n) (y.val n) ≤ R + S :=
        (dist_triangle (x.val n) (o n) (y.val n)).trans (by
          rw [dist_comm (x.val n)]; exact add_le_add (hR n) (hS n))
      calc
        _ ≤ dist (o n) (x.val n) + dist (x.val n)
          (CATZero.segment (h n) (x.val n) (y.val n) t) := dist_triangle _ _ _
        _ = dist (o n) (x.val n) + t * dist (x.val n) (y.val n) := by
          rw [CATZero.segment_left (h n) _ _ ht]
        _ ≤ R + dist (x.val n) (y.val n) := add_le_add (hR n)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

lemma segment_val (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (segment h x y t).val n = CATZero.segment (h n) (x.val n) (y.val n) t := by
  simp only [segment, dite_eq_left ht]

lemma segment_zero (x y : Bounded U X o) : segment h x y 0 = x := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).1

lemma segment_one (x y : Bounded U X o) : segment h x y 1 = y := by
  apply Bounded.ext
  funext n
  rw [segment_val h x y (by norm_num)]
  exact (CATZero.segment_spec (h n) _ _).2.1

lemma segment_dist (x y : Bounded U X o) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point (segment h x y s)) (point (segment h x y t)) =
      |s - t| * dist (point x) (point y) := by
  apply tendsto_nhds_unique (tendsto_point_dist _ _)
  convert (tendsto_point_dist x y).const_mul |s - t| using 1
  funext n
  rw [segment_val h x y hs, segment_val h x y ht, CATZero.segment_dist (h n) _ _ hs ht]

lemma segment_cn (x y z : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (point z) (point (segment h x y t)) ^ 2 ≤
      (1 - t) * dist (point z) (point x) ^ 2 + t * dist (point z) (point y) ^ 2 -
        t * (1 - t) * dist (point x) (point y) ^ 2 := by
  apply le_of_tendsto_of_tendsto ((tendsto_point_dist z (segment h x y t)).pow 2)
    ((((tendsto_point_dist z x).pow 2).const_mul (1 - t)).add
      (((tendsto_point_dist z y).pow 2).const_mul t) |>.sub
        (((tendsto_point_dist x y).pow 2).const_mul (t * (1 - t))))
  apply Filter.Eventually.of_forall
  intro n
  dsimp only
  rw [segment_val h x y ht]
  exact CATZero.segment_cn (h n) _ _ _ ht

include h

/-- CAT(0) comparison survives this metric ultralimit, proved directly from CN
and the convergence of every bounded pair of coordinate sections. -/
theorem catZero : CATZero (Space (U := U) (X := X) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  refine ⟨fun t => point (segment h x y t), ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [segment_zero]
    rfl
  · dsimp only
    rw [segment_one]
    rfl
  · exact fun s hs t ht => segment_dist h x y hs ht
  · intro z t ht
    obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
    exact segment_cn h x y z ht

/-- Uniqueness identifies actual chosen limit segments, not just their endpoints. -/
lemma point_segment (x y : Bounded U X o) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point (segment h x y t) = CATZero.segment (catZero h) (point x) (point y) t := by
  apply CATZero.eq_segment_of_dist (catZero h) ht
  · have he := segment_dist h x y (s := 0) (by norm_num) ht
    rw [segment_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at he
    exact he
  · have he := segment_dist h x y ht (t := 1) (by norm_num)
    rw [segment_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at he
    simpa only [neg_sub] using he

end MetricLimit
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology

/-- A one-sided error estimate suffices; the action-dependent errors need not
converge, and no illicit interchange of angle and ultralimit is used. -/
theorem le_of_tendsto_upper_error {α : Type*} {l : Filter α} [l.NeBot]
    {f g e : α → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, e n < ε)
    (hfg : ∀ᶠ n in l, f n ≤ g n + e n) : a ≤ b := by
  by_contra hab
  have hab' : b < a := lt_of_not_ge hab
  have hε : 0 < (a - b) / 2 := by linarith
  have hb : a ≤ b + (a - b) / 2 :=
    le_of_tendsto_of_tendsto hf (hg.add_const ((a - b) / 2)) (by
      filter_upwards [he _ hε, hfg] with n hn hfn
      exact hfn.trans (add_le_add_right hn.le _))
  linarith

namespace MetricLimit
universe u
variable {U : Ultrafilter ℕ} {X : ℕ → Type u} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

lemma tendsto_point_dist_sq (x y : Bounded U X o) :
    Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) U (𝓝 (dist (point x) (point y) ^ 2)) :=
  (tendsto_point_dist x y).pow 2

lemma dist_sq_eq_of_tendsto (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o)
    {a : ℝ} (ha : Tendsto (fun n => dist (x.val n) (y.val n) ^ 2) atTop (𝓝 a)) :
    dist (point x) (point y) ^ 2 = a :=
  tendsto_nhds_unique (tendsto_point_dist_sq x y) (ha.mono_left hU)

lemma lower_of_eventually (hU : (U : Filter ℕ) ≤ atTop) (x y : Bounded U X o) {a : ℝ}
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, a - ε ≤ dist (x.val n) (y.val n) ^ 2) :
    a ≤ dist (point x) (point y) ^ 2 := by
  by_contra hn
  have he : 0 < (a - dist (point x) (point y) ^ 2) / 2 := by linarith
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_point_dist_sq x y) (hU (ha _ he))
  linarith

end MetricLimit
end HyperbolicObstruction



noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction
namespace MetricScale
universe u
variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

def isometryEquiv (e : X ≃ᵢ X) : Space r hr X ≃ᵢ Space r hr X where
  toFun x := ⟨e x.val⟩
  invFun x := ⟨e.symm x.val⟩
  left_inv x := by ext; exact e.symm_apply_apply _
  right_inv x := by ext; exact e.apply_symm_apply _
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change r * dist (e x.val) (e y.val) = r * dist x.val y.val
    rw [e.isometry.dist_eq]

def action {G : Type*} [Group G] (A : G →* (X ≃ᵢ X)) :
    G →* (Space r hr X ≃ᵢ Space r hr X) where
  toFun g := isometryEquiv (A g)
  map_one' := by ext x; change A 1 x.val = x.val; simp
  map_mul' g k := by
    ext x
    change A (g * k) x.val = A g (A k x.val)
    rw [map_mul, IsometryEquiv.mul_apply]

lemma action_val {G : Type*} [Group G] (A : G →* (X ≃ᵢ X)) (g : G) (x : Space r hr X) :
    (action A g x).val = A g x.val := rfl

end MetricScale

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

theorem displacement_inv (A : G →* (X ≃ᵢ X)) (x : X) (g : G) :
    dist x (A g⁻¹ x) = dist x (A g x) := by
  have hh := (A g).isometry.dist_eq x (A g⁻¹ x)
  have he : A g (A g⁻¹ x) = x := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, dist_comm] at hh
  exact hh.symm

theorem displacement_mul_le (A : G →* (X ≃ᵢ X)) (x : X) (g k : G) :
    dist x (A (g * k) x) ≤ dist x (A g x) + dist x (A k x) := by
  calc
    _ ≤ dist x (A g x) + dist (A g x) (A (g * k) x) := dist_triangle _ _ _
    _ = _ := by rw [map_mul, IsometryEquiv.mul_apply, (A g).isometry.dist_eq]

theorem displacement_prod_le (A : G →* (X ≃ᵢ X)) (x : X) (w : List G) :
    dist x (A w.prod x) ≤ (w.map (fun g => dist x (A g x))).sum := by
  induction w with
  | nil => simp
  | cons g w ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (displacement_mul_le A x g w.prod).trans (add_le_add le_rfl ih)

theorem six_letter_displacement_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] (A : G →* (X ≃ᵢ X)) (x : X) (letter : ι → G)
    (hen : (𝔼 i, dist x (A (letter i) x) ^ 2) = 1)
    (a : G) (κ : FiniteLaw α) (row : α → Fin 5 → ι)
    (hrow : ∀ b, (List.ofFn (letter ∘ row b)).prod = a⁻¹)
    {R : ℝ} (hmarg : ∀ j i, (κ.map (fun b => row b j)).mass i ≤ R / Fintype.card ι) :
    dist x (A a x) ^ 2 ≤ 25 * R := by
  have hb : ∀ b, dist x (A a x) ^ 2 ≤ 5 * ∑ j, dist x (A (letter (row b j)) x) ^ 2 := by
    intro b
    have hp := displacement_prod_le A x (List.ofFn (letter ∘ row b))
    rw [hrow b, displacement_inv A x a, List.map_ofFn, List.sum_ofFn] at hp
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin 5 => dist x (A (letter (row b j)) x))
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hc
    have hs := (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))).mpr hp
    exact hs.trans hc
  have hh := κ.expect_mono hb
  rw [κ.expect_const, κ.expect_mul, κ.expect_sum] at hh
  have hj : ∀ j : Fin 5, κ.expect (fun b => dist x (A (letter (row b j)) x) ^ 2) ≤ R := by
    intro j
    have he := κ.expect_map_le_uniform (fun b => row b j) (hmarg j)
      (fun i => dist x (A (letter i) x) ^ 2) (fun _ => sq_nonneg _)
    simpa only [Function.comp_def, hen, mul_one] using he
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

/-- Exact normalized displacement minimum obtained by rescaling the actual action. -/
theorem normalized_minimum [Nonempty X] [ProperSpace X] [Infinite G]
    {ι : Type*} [Fintype ι] [Nonempty ι] (A : GeometricAction G X) (letter : ι → G)
    (hgen : Subgroup.closure (Set.range letter) = ⊤) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ o : MetricScale.Space r hr X,
      (𝔼 i, dist o (MetricScale.action A.act (letter i) o) ^ 2) = 1 ∧
      ∀ y : MetricScale.Space r hr X,
        (∑ i, dist o (MetricScale.action A.act (letter i) o) ^ 2) ≤
        ∑ i, dist y (MetricScale.action A.act (letter i) y) ^ 2 := by
  obtain ⟨x, hx⟩ := A.energy_minimum letter
  let E : ℝ := 𝔼 i, dist x (A.act (letter i) x) ^ 2
  have hE : 0 < E := by
    dsimp only [E]
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (A.energy_pos letter hgen x) (by positivity)
  let r : ℝ := 1 / Real.sqrt E
  have hr : 0 < r := one_div_pos.mpr (Real.sqrt_pos.mpr hE)
  have hrsq : r ^ 2 = 1 / E := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hE.le]
  refine ⟨r, hr, ⟨x⟩, ?_, ?_⟩
  · simp only [MetricScale.dist_eq, MetricScale.action_val, mul_pow]
    rw [← Finset.mul_expect, hrsq]
    exact one_div_mul_cancel hE.ne'
  · intro y
    simp only [MetricScale.dist_eq, MetricScale.action_val, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hx y.val) (sq_nonneg r)

end IsometricAction
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Template
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators
/-- All incidences except Y_D--CD. Both sides have fixed named positions. -/
abbrev Edge := {p : Fin 11 × Fin 7 // Incident (pointOfRepresentative p.1) p.2 ∧ p ≠ (10,4)}

def isLoose (e : Edge) : Prop := e.val = (3,4)

instance (e : Edge) : Decidable (isLoose e) := inferInstanceAs (Decidable (_ = _))

def fan (i : Fin 7) : Finset Edge :=
  Finset.univ.filter (fun e => pointOfRepresentative e.val.1 = i ∧ ¬isLoose e)

lemma card_edges : Fintype.card Edge = 32 := by decide

lemma card_fan : ∀ i : Fin 7, (fan i).card = ![6,6,6,4,3,3,3] i := by decide

def code (e : Edge) : ℕ := 7 * e.val.1.val + e.val.2.val

/-- One canonical orientation of each unoriented nonbacktracking two-edge path. -/
abbrev TwoPath := {p : Edge × Edge // code p.1 < code p.2 ∧
  (p.1.val.1 = p.2.val.1 ∨ p.1.val.2 = p.2.val.2)}

lemma card_twoPaths : Fintype.card TwoPath = 90 := by decide

abbrev Field := Edge ⊕ (TwoPath × Fin 2)

instance instFieldDecidableEq : DecidableEq Field := instDecidableEqSum

lemma card_fields : Fintype.card Field = 212 := by
  simp [Fintype.card_sum, Fintype.card_prod, card_twoPaths, card_edges]


/-- The fan membership partition includes the unique loose edge separately. -/
lemma partition_per_edge : ∀ e : Edge,
    (if isLoose e then 1 else 0) + (∑ i, if e ∈ fan i then 1 else 0) = (1 : ℕ) := by
  decide

def fanCount (W : Finset Edge) (i : Fin 7) : ℕ := (W ∩ fan i).card

def looseCount (W : Finset Edge) : ℕ := (W.filter isLoose).card

lemma count_partition (W : Finset Edge) :
    W.card = looseCount W + ∑ i, fanCount W i := by
  classical
  calc
    W.card = ∑ e ∈ W, (1 : ℕ) := by simp
    _ = ∑ e ∈ W, ((if isLoose e then 1 else 0) +
        ∑ i, if e ∈ fan i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (partition_per_edge e).symm
    _ = looseCount W + ∑ i, fanCount W i := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      · simp [looseCount]
      · apply Finset.sum_congr rfl
        intro i _
        simp [fanCount]

lemma fanCount_le (W : Finset Edge) (i : Fin 7) : fanCount W i ≤ (fan i).card :=
  Finset.card_le_card Finset.inter_subset_right

lemma fanCount_eq_iff (W : Finset Edge) (i : Fin 7) :
    fanCount W i = (fan i).card ↔ fan i ⊆ W := by
  unfold fanCount
  constructor
  · intro hc
    have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hc.ge
    exact Finset.inter_eq_right.mp he
  · intro hs
    rw [Finset.inter_eq_right.mpr hs]

lemma fan_card_lower (i : Fin 7) : 3 ≤ (fan i).card := by
  rw [card_fan]
  fin_cases i <;> decide

/-- Each fan retains two units of critical exponent even when fully charged. -/
def fanScore (W : Finset Edge) (i : Fin 7) : ℤ :=
  fanCount W i - if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0

lemma fanScore_lower (W : Finset Edge) (i : Fin 7) :
    (min (fanCount W i) 2 : ℕ) ≤ fanScore W i := by
  have ha := fanCount_le W i
  have hk := fan_card_lower i
  unfold fanScore
  by_cases h : fan i ⊆ W
  · have he := (fanCount_eq_iff W i).mpr h
    simp only [h, ite_true]
    omega
  · simp only [h, ite_false, sub_zero]
    exact_mod_cast min_le_left (fanCount W i) 2

lemma fanScore_nonneg (W : Finset Edge) (i : Fin 7) : 0 ≤ fanScore W i :=
  (Nat.cast_nonneg _).trans (fanScore_lower W i)

def coreExponent (W : Finset Edge) : ℤ :=
  W.card - (∑ i, if fan i ⊆ W then ((fan i).card : ℤ) - 2 else 0) -
    if W = Finset.univ then 12 else 0

lemma coreExponent_decompose (W : Finset Edge) :
    coreExponent W = looseCount W + ∑ i, fanScore W i -
      if W = Finset.univ then 12 else 0 := by
  unfold coreExponent fanScore
  rw [count_partition W, Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib]
  ring

lemma coreExponent_univ : coreExponent Finset.univ = 3 := by
  decide

lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    min (∑ i ∈ s, a i) 2 ≤ ∑ i ∈ s, min (a i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    omega

lemma coreExponent_lower (W : Finset Edge) :
    (min W.card 2 : ℕ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    have hmin := min_le_right (Finset.univ : Finset Edge).card 2
    omega
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero]
    have hs : (∑ i, (min (fanCount W i) 2 : ℕ) : ℤ) ≤ ∑ i, fanScore W i :=
      Finset.sum_le_sum (fun i _ => fanScore_lower W i)
    have hs' := min_sum_le_sum_min Finset.univ (fanCount W)
    have hw := count_partition W
    have hm : min W.card 2 ≤ looseCount W + ∑ i, min (fanCount W i) 2 := by omega
    have hc : ((min W.card 2 : ℕ) : ℤ) ≤ (looseCount W : ℤ) +
        ((∑ i, min (fanCount W i) 2 : ℕ) : ℤ) := by exact_mod_cast hm
    rw [Nat.cast_sum] at hc
    linarith

/-- Admissibility of core-field sets, retaining the exact three/two quotas. -/
def CoreAdmissible (S : Finset Edge) : Prop :=
  S.card ≤ 3 ∧ ∀ i, fanCount S i ≤ 2

lemma coreExponent_admissible (S W : Finset Edge) (hS : CoreAdmissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ coreExponent W := by
  by_cases h : W = Finset.univ
  · subst W
    rw [coreExponent_univ]
    exact_mod_cast hS.1
  · rw [coreExponent_decompose, ite_eq_right h, sub_zero, count_partition S,
      Nat.cast_add, Nat.cast_sum]
    apply add_le_add
    · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSW)
    · apply Finset.sum_le_sum
      intro i _
      have hm : fanCount S i ≤ fanCount W i :=
        Finset.card_le_card (Finset.inter_subset_inter_right hSW)
      have ha := hS.2 i
      have hmin : fanCount S i ≤ min (fanCount W i) 2 := le_min hm ha
      exact (by exact_mod_cast hmin : (fanCount S i : ℤ) ≤
        (min (fanCount W i) 2 : ℕ)).trans (fanScore_lower W i)


/-- The four coordinates of a square row: two core fields and two private ones. -/
def squareSupport (τ : TwoPath) : Finset Field :=
  {Sum.inl τ.val.1, Sum.inl τ.val.2, Sum.inr (τ, 0), Sum.inr (τ, 1)}

def freshFields (W : Finset Field) (τ : TwoPath) : Finset (Fin 2) :=
  Finset.univ.filter (fun j : Fin 2 => (Sum.inr (τ, j) : Field) ∈ W)

def freshCount (W : Finset Field) (τ : TwoPath) : ℕ := (freshFields W τ).card

lemma freshCount_le (W : Finset Field) (τ : TwoPath) : freshCount W τ ≤ 2 := by
  unfold freshCount
  have h : freshFields W τ ⊆ Finset.univ := Finset.subset_univ _
  exact (Finset.card_le_card h).trans (by simp)

lemma freshCount_eq_two_iff (W : Finset Field) (τ : TwoPath) :
    freshCount W τ = 2 ↔ ∀ j : Fin 2, Sum.inr (τ, j) ∈ W := by
  classical
  simpa only [freshCount, freshFields, Finset.card_univ, Fintype.card_fin,
    Finset.mem_univ, forall_const] using
    (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin 2)))
      (p := fun j => (Sum.inr (τ, j) : Field) ∈ W))

private lemma card_sum_prod {E T J : Type*} [Fintype E] [Fintype T] [Fintype J]
    [DecidableEq E] [DecidableEq T] [DecidableEq J] (W : Finset (E ⊕ (T × J))) :
    W.card = W.toLeft.card + ∑ t, (Finset.univ.filter
      (fun j => (Sum.inr (t, j) : E ⊕ (T × J)) ∈ W)).card := by
  classical
  calc
    W.card = ∑ x : E ⊕ (T × J), if x ∈ W then (1 : ℕ) else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type]
      congr 1
      · have he : (Finset.univ.filter (fun a : E =>
              (Sum.inl a : E ⊕ (T × J)) ∈ W)) = W.toLeft := by ext; simp
        simp only [Finset.sum_boole]
        exact congrArg Finset.card he
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro t _
        simp

lemma count_split (W : Finset Field) :
    W.card = W.toLeft.card + ∑ τ, freshCount W τ := by
  have hc := card_sum_prod (E := Edge) (T := TwoPath) (J := Fin 2) W
  exact hc

def freshScore (W : Finset Field) (τ : TwoPath) : ℤ :=
  freshCount W τ - if squareSupport τ ⊆ W then 2 else 0

lemma freshScore_nonneg (W : Finset Field) (τ : TwoPath) : 0 ≤ freshScore W τ := by
  unfold freshScore
  by_cases h : squareSupport τ ⊆ W
  · have hc : freshCount W τ = 2 := by
      rw [freshCount_eq_two_iff]
      intro j
      apply h
      fin_cases j <;> simp [squareSupport]
    simp [h, hc]
  · simp [h]

lemma twoPath_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hlt := τ.property.1
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

lemma no_square_of_small_core (W : Finset Field) (hW : W.toLeft.card < 2)
    (τ : TwoPath) : ¬squareSupport τ ⊆ W := by
  intro h
  have hs : {τ.val.1, τ.val.2} ⊆ W.toLeft := by
    intro e he
    rw [Finset.mem_toLeft]
    apply h
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [squareSupport]
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair (twoPath_ne τ)] at hc
  omega

lemma coreExponent_small (W : Finset Edge) (hW : W.card < 2) :
    coreExponent W = W.card := by
  have hn (i : Fin 7) : ¬fan i ⊆ W := by
    intro hs
    have hcard := Finset.card_le_card hs
    have hl := fan_card_lower i
    omega
  have hu : W ≠ Finset.univ := by
    intro he
    subst W
    have hc := card_edges
    simp only [Finset.card_univ] at hW
    omega
  simp [coreExponent, hn, hu]

def criticalExponent (W : Finset Field) : ℤ :=
  coreExponent W.toLeft + ∑ τ, freshScore W τ

/-- Source Lemma `sample:lem-budget`, first inequality, for the actual template. -/
theorem criticalExponent_lower (W : Finset Field) :
    ((min 2 W.card : ℕ) : ℤ) ≤ criticalExponent W := by
  have hnonneg : 0 ≤ ∑ τ, freshScore W τ :=
    Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
  by_cases hW : W.toLeft.card < 2
  · have he : criticalExponent W = W.card := by
      simp only [criticalExponent, coreExponent_small _ hW, freshScore,
        no_square_of_small_core W hW, ite_false, sub_zero]
      rw [count_split W, Nat.cast_add, Nat.cast_sum]
    rw [he]
    exact_mod_cast min_le_right 2 W.card
  · have hc := coreExponent_lower W.toLeft
    have hm : min W.toLeft.card 2 = 2 := by omega
    rw [hm] at hc
    have hmin : ((min 2 W.card : ℕ) : ℤ) ≤ 2 := by exact_mod_cast min_le_left 2 W.card
    unfold criticalExponent
    omega

/-- Exact admissibility from Definition 2.3 of the manuscript. -/
def Admissible (S : Finset Field) : Prop :=
  (S.toRight = ∅ ∧ CoreAdmissible S.toLeft) ∨
    ∃ τ : TwoPath, S ⊆ squareSupport τ ∧ S.card ≤ 2

/-- Source Lemma `sample:lem-budget`, the strengthened admissible-set budget. -/
theorem criticalExponent_admissible (S W : Finset Field) (hS : Admissible S)
    (hSW : S ⊆ W) : (S.card : ℤ) ≤ criticalExponent W := by
  rcases hS with ⟨hS0, hcore⟩ | ⟨τ, _, hc⟩
  · have he : S.card = S.toLeft.card := by
      have hh := Finset.card_toLeft_add_card_toRight (u := S)
      rw [hS0, Finset.card_empty, add_zero] at hh
      exact hh.symm
    rw [he]
    have hbase := coreExponent_admissible S.toLeft W.toLeft hcore
      (Finset.toLeft_subset_toLeft hSW)
    have hz : 0 ≤ ∑ τ, freshScore W τ :=
      Finset.sum_nonneg (fun τ _ => freshScore_nonneg W τ)
    unfold criticalExponent
    omega
  · have hcard := Finset.card_le_card hSW
    have hi : S.card ≤ min 2 W.card := le_min hc hcard
    exact (by exact_mod_cast hi : (S.card : ℤ) ≤
      ((min 2 W.card : ℕ) : ℤ)).trans (criticalExponent_lower W)

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroCertificate
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- The literal 15-vertex macro graph: point and line vertices, and the single
subdivision vertex of the exceptional incidence D--CD. -/
abbrev Vertex := (Fin 7 ⊕ Fin 7) ⊕ Unit

def point (i : Fin 7) : Vertex := .inl (.inl i)
def line (l : Fin 7) : Vertex := .inl (.inr l)
def exceptional : Vertex := .inr ()

def Adjacent : Vertex → Vertex → Prop
  | .inl (.inl i), .inl (.inr l) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inr l), .inl (.inl i) => Incident i l ∧ (i,l) ≠ (3,4)
  | .inl (.inl i), .inr _ => i = 3
  | .inr _, .inl (.inl i) => i = 3
  | .inl (.inr l), .inr _ => l = 4
  | .inr _, .inl (.inr l) => l = 4
  | _, _ => False
instance (a b : Vertex) : Decidable (Adjacent a b) := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> unfold Adjacent <;> infer_instance

lemma adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a := by
  rcases a with ((i|l)|⟨⟩) <;> rcases b with ((j|m)|⟨⟩) <;> exact h

lemma adjacent_ne {a b : Vertex} (h : Adjacent a b) : a ≠ b := by
  rintro rfl
  rcases a with ((i|l)|⟨⟩) <;> exact h

/-- Keep at most the specified two points, but retain every line and the
subdivision vertex. Such an induced graph is a forest. -/
def Allowed (p q : Fin 7) : Vertex → Prop
  | .inl (.inl i) => i = p ∨ i = q
  | _ => True
instance (p q : Fin 7) (a : Vertex) : Decidable (Allowed p q a) := by
  rcases a with ((i|l)|⟨⟩) <;> unfold Allowed <;> infer_instance

/-- A leaf-elimination certificate, rooted at p. Ranks strictly rise towards
the unique common line and the root; the exceptional rank subdivides its edge.
This is a formula on the actual seven Fano vectors, not a graph hypothesis. -/
def rank (p q : Fin 7) : Vertex → ℕ
  | .inl (.inl i) => if i = p then 8 else if i = q then 4 else 0
  | .inl (.inr l) => if p ≠ q ∧ Incident p l ∧ Incident q l then 6 else 2
  | .inr _ => if (3:Fin 7) = p ∨ (3:Fin 7) = q then
      if p ≠ q ∧ Incident p 4 ∧ Incident q 4 then if p = 3 then 7 else 5 else 3
    else 1

def Certificate (p q : Fin 7) : Prop :=
  ∀ v a b : Vertex, (Allowed p q v ∧ Allowed p q a ∧ Allowed p q b ∧
    Adjacent v a ∧ Adjacent v b ∧ rank p q v ≤ rank p q a ∧ rank p q v ≤ rank p q b) → a = b
instance (p q : Fin 7) : Decidable (Certificate p q) := by
  unfold Certificate
  infer_instance

private lemma certificate_0_0 : Certificate 0 0 := by decide
private lemma certificate_0_1 : Certificate 0 1 := by decide
private lemma certificate_0_2 : Certificate 0 2 := by decide
private lemma certificate_0_3 : Certificate 0 3 := by decide
private lemma certificate_0_4 : Certificate 0 4 := by decide
private lemma certificate_0_5 : Certificate 0 5 := by decide
private lemma certificate_0_6 : Certificate 0 6 := by decide
private lemma certificate_1_0 : Certificate 1 0 := by decide
private lemma certificate_1_1 : Certificate 1 1 := by decide
private lemma certificate_1_2 : Certificate 1 2 := by decide
private lemma certificate_1_3 : Certificate 1 3 := by decide
private lemma certificate_1_4 : Certificate 1 4 := by decide
private lemma certificate_1_5 : Certificate 1 5 := by decide
private lemma certificate_1_6 : Certificate 1 6 := by decide
private lemma certificate_2_0 : Certificate 2 0 := by decide
private lemma certificate_2_1 : Certificate 2 1 := by decide
private lemma certificate_2_2 : Certificate 2 2 := by decide
private lemma certificate_2_3 : Certificate 2 3 := by decide
private lemma certificate_2_4 : Certificate 2 4 := by decide
private lemma certificate_2_5 : Certificate 2 5 := by decide
private lemma certificate_2_6 : Certificate 2 6 := by decide
private lemma certificate_3_0 : Certificate 3 0 := by decide
private lemma certificate_3_1 : Certificate 3 1 := by decide
private lemma certificate_3_2 : Certificate 3 2 := by decide
private lemma certificate_3_3 : Certificate 3 3 := by decide
private lemma certificate_3_4 : Certificate 3 4 := by decide
private lemma certificate_3_5 : Certificate 3 5 := by decide
private lemma certificate_3_6 : Certificate 3 6 := by decide
private lemma certificate_4_0 : Certificate 4 0 := by decide
private lemma certificate_4_1 : Certificate 4 1 := by decide
private lemma certificate_4_2 : Certificate 4 2 := by decide
private lemma certificate_4_3 : Certificate 4 3 := by decide
private lemma certificate_4_4 : Certificate 4 4 := by decide
private lemma certificate_4_5 : Certificate 4 5 := by decide
private lemma certificate_4_6 : Certificate 4 6 := by decide
private lemma certificate_5_0 : Certificate 5 0 := by decide
private lemma certificate_5_1 : Certificate 5 1 := by decide
private lemma certificate_5_2 : Certificate 5 2 := by decide
private lemma certificate_5_3 : Certificate 5 3 := by decide
private lemma certificate_5_4 : Certificate 5 4 := by decide
private lemma certificate_5_5 : Certificate 5 5 := by decide
private lemma certificate_5_6 : Certificate 5 6 := by decide
private lemma certificate_6_0 : Certificate 6 0 := by decide
private lemma certificate_6_1 : Certificate 6 1 := by decide
private lemma certificate_6_2 : Certificate 6 2 := by decide
private lemma certificate_6_3 : Certificate 6 3 := by decide
private lemma certificate_6_4 : Certificate 6 4 := by decide
private lemma certificate_6_5 : Certificate 6 5 := by decide
private lemma certificate_6_6 : Certificate 6 6 := by decide

lemma certificate (p q : Fin 7) : Certificate p q := by
  fin_cases p <;> fin_cases q
  · exact certificate_0_0
  · exact certificate_0_1
  · exact certificate_0_2
  · exact certificate_0_3
  · exact certificate_0_4
  · exact certificate_0_5
  · exact certificate_0_6
  · exact certificate_1_0
  · exact certificate_1_1
  · exact certificate_1_2
  · exact certificate_1_3
  · exact certificate_1_4
  · exact certificate_1_5
  · exact certificate_1_6
  · exact certificate_2_0
  · exact certificate_2_1
  · exact certificate_2_2
  · exact certificate_2_3
  · exact certificate_2_4
  · exact certificate_2_5
  · exact certificate_2_6
  · exact certificate_3_0
  · exact certificate_3_1
  · exact certificate_3_2
  · exact certificate_3_3
  · exact certificate_3_4
  · exact certificate_3_5
  · exact certificate_3_6
  · exact certificate_4_0
  · exact certificate_4_1
  · exact certificate_4_2
  · exact certificate_4_3
  · exact certificate_4_4
  · exact certificate_4_5
  · exact certificate_4_6
  · exact certificate_5_0
  · exact certificate_5_1
  · exact certificate_5_2
  · exact certificate_5_3
  · exact certificate_5_4
  · exact certificate_5_5
  · exact certificate_5_6
  · exact certificate_6_0
  · exact certificate_6_1
  · exact certificate_6_2
  · exact certificate_6_3
  · exact certificate_6_4
  · exact certificate_6_5
  · exact certificate_6_6


end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroCycle
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.MacroGraph
open IncidenceTemplate

/-- Every nonempty vertex subset all of whose vertices have two distinct
neighbors in the subset contains at least three point vertices. -/
theorem three_points (S : Finset Vertex) (hne : S.Nonempty)
    (hn : ∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Adjacent v a ∧ Adjacent v b) :
    3 ≤ (Finset.univ.filter (fun i => point i ∈ S)).card := by
  classical
  by_contra! hc
  let P := Finset.univ.filter (fun i => point i ∈ S)
  have hP : P.card ≤ 2 := by dsimp [P]; omega
  obtain ⟨p,q,hpq⟩ : ∃ p q : Fin 7, ∀ i ∈ P, i = p ∨ i = q := by
    rcases Nat.lt_or_eq_of_le hP with h | h
    · have h' : P.card ≤ 1 := by omega
      by_cases hp : P.Nonempty
      · obtain ⟨p,hp⟩ := hp
        exact ⟨p,p,fun i hi => Or.inl ((Finset.card_le_one.mp h') i hi p hp)⟩
      · exact ⟨0,0,fun i hi => False.elim (hp ⟨i,hi⟩)⟩
    · obtain ⟨p,q,_,hpq⟩ := Finset.card_eq_two.mp h
      refine ⟨p,q,?_⟩
      intro i hi
      simpa only [hpq,Finset.mem_insert,Finset.mem_singleton] using hi
  have ha : ∀ v ∈ S, Allowed p q v := by
    intro v hv
    rcases v with ((i|l)|⟨⟩)
    · apply hpq i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    · trivial
    · trivial
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S (rank p q) hne
  obtain ⟨a,haS,b,hbS,hab,hva,hvb⟩ := hn v hv
  exact hab (certificate p q v a b ⟨ha v hv, ha a haS, ha b hbS, hva, hvb,
    hmin a haS, hmin b hbS⟩)

/-- A cyclic simple macro polygon with at least three sides, expressed by its
actual vertices and successor. The normal-form splitting must produce this
data; all template bounds below are derived. -/
structure Polygon where
  n : ℕ
  vertex : Fin n → Vertex
  next : Equiv.Perm (Fin n)
  injective : Function.Injective vertex
  adjacent : ∀ i, Adjacent (vertex i) (vertex (next i))
  no_backtrack : ∀ i, next (next i) ≠ i

namespace Polygon
variable (P : Polygon)

def vertices : Finset Vertex := Finset.univ.image P.vertex

def points : Finset (Fin 7) := Finset.univ.filter (fun i => point i ∈ P.vertices)

lemma perimeter_le : P.n ≤ 15 := by
  have h := Fintype.card_le_of_injective P.vertex P.injective
  simpa [Vertex] using h

lemma two_neighbors : ∀ v ∈ P.vertices, ∃ a ∈ P.vertices, ∃ b ∈ P.vertices,
    a ≠ b ∧ Adjacent v a ∧ Adjacent v b := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨P.vertex (P.next i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,
    P.vertex (P.next.symm i),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_,P.adjacent i,?_⟩
  · intro h
    have hi := P.injective h
    have he := congrArg P.next hi
    simp only [Equiv.apply_symm_apply] at he
    exact P.no_backtrack i he
  · have h := adjacent_symm (P.adjacent (P.next.symm i))
    simpa only [Equiv.apply_symm_apply] using h

lemma points_ge (h : 0 < P.n) : 3 ≤ P.points.card := by
  apply three_points P.vertices _ P.two_neighbors
  exact ⟨P.vertex ⟨0,h⟩,Finset.mem_image.mpr ⟨⟨0,h⟩,Finset.mem_univ _,rfl⟩⟩

end Polygon
end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.MacroWalk
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.MacroGraph

def graph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := ⟨fun _ adjacent => adjacent_ne adjacent rfl⟩

/-- The actual vertex-simple macro polygon obtained from a library cycle. -/
def ofCycle {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) : Polygon where
  n := p.length
  vertex i := p.getVert i.val
  next := finRotate p.length
  injective := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) h
  adjacent := by
    intro i
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
    have h := p.adj_getVert_succ i.isLt
    change Adjacent (p.getVert i.val) (p.getVert (i.val + 1)) at h
    change Adjacent (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [finRotate_apply,Fin.val_add]
    by_cases hi : i.val + 1 < p.length
    · simpa only [hone,
        Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = p.length := by omega
      simpa only [hone,
        he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using h
  no_backtrack := by
    intro i he
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    simp only [finRotate_apply] at he
    have hval := congrArg Fin.val he
    have h3 := hp.three_le_length
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add,hone] at hval
    by_cases h1 : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.val + 2 < p.length
      · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hval
        omega
      · rw [show i.val + 1 + 1 = p.length by omega, Nat.mod_self] at hval
        omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < p.length by omega)] at hval
      omega

theorem cycle_perimeter {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    p.length ≤ 15 := (ofCycle p hp).perimeter_le

theorem cycle_points {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    3 ≤ (ofCycle p hp).points.card :=
  (ofCycle p hp).points_ge (by have := hp.three_le_length; exact lt_of_lt_of_le (by decide) this)

/-- Literal top-cone walks, including all repeats, have a finite simple-cycle
normalization preserving any specified antisymmetric lifted triangle chain.
No minimum diagram or abstract polygon hypothesis is used here. -/
theorem normalize_walk {A : Type*} [AddCommGroup A]
    (c : graph.Dart → A) (hc : ∀ d, c d.symm = -c d)
    {u : Vertex} (p : graph.Walk u u) :
    ∃ cs : List (ConeWalks.Circuit graph),
      ConeWalks.chain c p = ConeWalks.total c cs ∧
      ConeWalks.perimeter cs ≤ p.length ∧
      ∀ q ∈ cs, q.2.val.length ≤ 15 ∧ 3 ≤ (ofCycle q.2.val q.2.property).points.card := by
  obtain ⟨cs,he,hl⟩ := ConeWalks.decompose_closed c hc p
  exact ⟨cs,he,hl,fun q _ => ⟨cycle_perimeter q.2.val q.2.property,cycle_points q.2.val q.2.property⟩⟩

end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IncidenceTemplate
section
namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction

namespace IncidenceTemplate

abbrev Row := Fin 7 ⊕ (Unit ⊕ TwoPath)

instance instRowDecidableEq : DecidableEq Row := instDecidableEqSum

lemma card_rows : Fintype.card Row = 98 := by
  simp [Fintype.card_sum, card_twoPaths]

/-- The 98 distinct array types of the exact master pattern. -/
def rowSupport : Row → Finset Field
  | Sum.inl i => (fan i).map Function.Embedding.inl
  | Sum.inr (Sum.inl _) => Finset.univ.map Function.Embedding.inl
  | Sum.inr (Sum.inr τ) => squareSupport τ

def rowCost : Row → ℤ
  | Sum.inl i => (fan i).card - 2
  | Sum.inr (Sum.inl _) => 12
  | Sum.inr (Sum.inr _) => 2

def pattern : SparsePattern.Pattern Field Row where
  support := rowSupport
  cost := rowCost
  nonneg r := by
    rcases r with i | (_ | τ)
    · have h := fan_card_lower i
      dsimp [rowCost]
      omega
    · norm_num [rowCost]
    · norm_num [rowCost]

lemma pattern_exponent (W : Finset Field) :
    pattern.exponent W = criticalExponent W := by
  classical
  change (W.card : ℤ) - (∑ r, if rowSupport r ⊆ W then rowCost r else 0) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  dsimp only [rowSupport, rowCost]
  simp only [Finset.map_inl_subset_iff_subset_toLeft, Finset.univ_subset_iff]
  rw [count_split, Nat.cast_add, Nat.cast_sum]
  unfold criticalExponent coreExponent freshScore
  rw [Finset.sum_sub_distrib]
  ring_nf
  rfl

lemma rowSupport_card (r : Row) : 3 ≤ (rowSupport r).card := by
  rcases r with i | (_ | τ)
  · simpa [rowSupport] using fan_card_lower i
  · simp [rowSupport, card_edges]
  · have hn := twoPath_ne τ
    simp [rowSupport, squareSupport, hn]

lemma admissible_card (S : Finset Field) (hS : Admissible S) : S.card ≤ 3 := by
  rcases hS with ⟨he, hc⟩ | ⟨τ, _, hc⟩
  · have hh := Finset.card_toLeft_add_card_toRight (u := S)
    rw [he, Finset.card_empty, add_zero] at hh
    exact hh ▸ hc.1
  · omega

lemma admissible_subset {S T : Finset Field} (hT : Admissible T)
    (hST : S ⊆ T) : Admissible S := by
  rcases hT with ⟨ht, hc, hf⟩ | ⟨τ, hs, hc⟩
  · left
    refine ⟨?_, (Finset.card_le_card (Finset.toLeft_subset_toLeft hST)).trans hc, ?_⟩
    · exact Finset.subset_empty.mp (ht ▸ Finset.toRight_subset_toRight hST)
    · intro i
      exact (Finset.card_le_card (Finset.inter_subset_inter_right
        (Finset.toLeft_subset_toLeft hST))).trans (hf i)
  · exact Or.inr ⟨τ, hST.trans hs, (Finset.card_le_card hST).trans hc⟩

/-- The closure and its whole-integer positive margin with no uninstantiated
budget hypotheses: this is the exact master-pattern closure of Section 4. -/
theorem exists_critical_closure (I : Finset Field) (e : Field) (he : e ∉ I)
    (hadm : Admissible (insert e I)) :
    ∃ U : Finset Field, I ⊆ U ∧ criticalExponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset Field, V.Nonempty → Disjoint V U →
        1 ≤ criticalExponent (U ∪ V) - criticalExponent U := by
  have hcard := admissible_card _ hadm
  rw [Finset.card_insert_of_notMem he] at hcard
  have hsmall : I.card ≤ 2 := by omega
  have hnone (r : Row) : ¬rowSupport r ⊆ I := by
    intro hs
    have hle := Finset.card_le_card hs
    have hlo := rowSupport_card r
    omega
  have hi : pattern.exponent I = I.card :=
    pattern.exponent_eq_card I hnone
  have hIadm := admissible_subset hadm (Finset.subset_insert e I)
  obtain ⟨U, hu, hc, heu, hgap⟩ := pattern.critical_closure I e he hi
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible I W hIadm hW)
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible _ W hadm hW)
  refine ⟨U, hu, ?_, heu, ?_⟩
  · simpa only [pattern_exponent] using hc
  · intro V hV hdis
    simpa only [pattern_exponent] using hgap V hV hdis

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI
end
