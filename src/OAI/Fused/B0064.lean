-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0027
import OAI.Fused.B0030
import OAI.Fused.B0029
import OAI.Fused.B0004
import OAI.Fused.B0011
import OAI.Fused.B0008

-- SOURCE OAI.Geometry.HyperbolicGroups.FinitePolygonVoltage
section
namespace OAI

/-! Literal source voltages on the mapping-cylinder triangulation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C G : Type*} [Group G]
variable (P : Data V E C) (v : E → G)

def signed (e : E × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def segment (q : P.Position) : G := if q.2.2.val = 1 then signed v (P.side q.1 q.2.1) else 1

def cornerOffset (q : P.Position) : G :=
  ((List.ofFn (fun i => signed v (P.side q.1 i))).take q.2.1.val).prod *
    (if q.2.2.val = 2 then signed v (P.side q.1 q.2.1) else 1)

lemma cornerOffset_next (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) : P.cornerOffset v (P.next q) = P.cornerOffset v q * P.segment v q := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [next,cornerOffset,segment]
  · simp [next,cornerOffset,segment]
  · simpa [next,cornerOffset,segment] using IntegralIncidence.group_prefix_rotate
      (fun i => signed v (P.side c i)) (h c) i

lemma next_next_ne (q : P.Position) : P.next (P.next q) ≠ q := by
  rcases q with ⟨c,i,j⟩
  intro h
  have hh := congrArg (fun a : P.Position => a.2.2.val) h
  fin_cases j <;> simp [next] at hh

lemma base_next (q : P.Position) : P.base (P.next q) =
    if q.2.2.val = 2 then P.old (P.start ((P.side q.1 q.2.1).1, !(P.side q.1 q.2.1).2))
    else if q.2.2.val = 0 then P.mid (P.side q.1 q.2.1).1 (P.side q.1 q.2.1).2
    else P.mid (P.side q.1 q.2.1).1 (!(P.side q.1 q.2.1).2) := by
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [base,next,dartStart]
  · simp [base,next,dartStart]
  · simpa [base,next,dartStart] using congrArg P.old (P.closed c i)

lemma base_ne_next (q : P.Position) : P.base q ≠ P.base (P.next q) := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  rcases he : P.side c i with ⟨e,b⟩
  fin_cases j <;> cases b <;> simp [base,dartStart,he]

variable [DecidableEq E]

/-- Only the middle third of each graph edge carries its original voltage. -/
def graphValue : (V ⊕ (E × Bool)) → (V ⊕ (E × Bool)) → G
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then signed v (e,a) else 1
  | _,_ => 1

lemma graphValue_self (a : (V ⊕ (E × Bool))) : graphValue (V := V) v a a = 1 := by
  rcases a with a|⟨e,b⟩ <;> simp [graphValue]

lemma graphValue_reverse (a b : (V ⊕ (E × Bool))) : graphValue (V := V) v b a = (graphValue (V := V) v a b)⁻¹ := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> try simp [graphValue]
  by_cases h : e = f
  · subst f; cases a <;> cases b <;> simp [signed]
  · simp [h,Ne.symm h]

variable [DecidableEq V] [DecidableEq C]

/-- The collar and cap formulas retain each occurrence's independent cornerOffset. -/
def value : P.Vertex → P.Vertex → G
  | .inl a, .inl b => graphValue (V := V) v a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then P.segment v q else 1
  | .inl a, .inr (.inr q) => (if P.graph a = P.base (P.next q) then P.segment v q else 1)⁻¹
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then P.segment v q else if q = P.next r then (P.segment v r)⁻¹ else 1
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then P.cornerOffset v q else 1
  | .inr (.inr q), .inr (.inl c) => (if c = q.1 then P.cornerOffset v q else 1)⁻¹
  | _,_ => 1

lemma value_self (a : P.Vertex) : P.value v a a = 1 := by
  rcases a with a|(c|q)
  · exact graphValue_self (V := V) v a
  · rfl
  · simp [value,Ne.symm (P.next_ne q)]

lemma value_reverse (a b : P.Vertex) : P.value v b a = (P.value v a b)⁻¹ := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r) <;> first | exact graphValue_reverse v _ _ | simp only [value,inv_inv,inv_one]
  by_cases h : r = P.next q
  · subst r
    simp [Ne.symm (P.next_next_ne q)]
  · by_cases h' : q = P.next r
    · subst q; simp [h]
    · simp [h,h']

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma base_graph (q : P.Position) : ∃ b : V ⊕ (E × Bool), P.base q = P.graph b := by
  dsimp [base,dartStart]
  split_ifs <;> exact ⟨_,rfl⟩

lemma value_outer_base (q : P.Position) : P.value v (P.outer q) (P.base q) = 1 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [value,hn]

lemma value_outer_nextbase (q : P.Position) :
    P.value v (P.outer q) (P.base (P.next q)) = P.segment v q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [value,hb]

lemma value_outer_next (q : P.Position) :
    P.value v (P.outer q) (P.outer (P.next q)) = P.segment v q := by simp [value]

lemma value_apex_outer (q : P.Position) :
    P.value v (P.apex q.1) (P.outer q) = P.cornerOffset v q := by simp [value]

lemma value_base_next (q : P.Position) :
    P.value v (P.base q) (P.base (P.next q)) = P.segment v q := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> simp [base,dartStart,value,graphValue,segment]

lemma collar_ordered (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (q : P.Position) :
    P.value v (P.outer q) (P.base q) * P.value v (P.base q) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.base (P.next q)) =
      P.value v (P.outer q) (P.base (P.next q)) ∧
    P.value v (P.outer q) (P.outer (P.next q)) * P.value v (P.outer (P.next q)) (P.apex q.1) =
      P.value v (P.outer q) (P.apex q.1) := by
  refine ⟨by simp [value_outer_base,value_base_next,value_outer_nextbase],
    by simp [value_outer_next,value_outer_base,value_outer_nextbase],?_⟩
  have hc : (P.next q).1 = q.1 := rfl
  rw [value_outer_next,P.value_reverse v (P.apex q.1) (P.outer (P.next q)),
    P.value_reverse v (P.apex q.1) (P.outer q)]
  rw [← hc, value_apex_outer,hc,value_apex_outer,cornerOffset_next P v h]
  simp

lemma facet_flat (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
    (f : P.Facet) {a b c : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f)
    (hc : c ∈ P.facet f) : P.value v a b * P.value v b c = P.value v a c := by
  cases f with
  | inl e =>
    dsimp [facet,graphFace] at ha hb hc
    split_ifs at ha hb hc <;> exact flat_two (P.value v) (P.value_self v) (P.value_reverse v) ha hb hc
  | inr q =>
    obtain ⟨h0,h1,h2⟩ := P.collar_ordered v h q.1
    dsimp [facet,collarFace] at ha hb hc
    split_ifs at ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h0 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h1 ha hb hc
    · exact flat_three (P.value v) (P.value_self v) (P.value_reverse v) h2 ha hb hc

/-- Every literal source relation gives a genuine topological voltage cover of
its finite simplicial mapping-cylinder realization. -/
def voltage (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1) :
    Voltage P.complex G where
  value := P.value v
  self := P.value_self v
  triangle a b c ht := by
    rcases ht.2 with hsmall|⟨f,hf⟩
    · have hab : a = b := Finset.card_le_one.mp hsmall a (by simp) b (by simp)
      have hbc : b = c := Finset.card_le_one.mp hsmall b (by simp) c (by simp)
      subst b; subst c
      simp [value_self]
    · exact P.facet_flat v h f (hf (by simp)) (hf (by simp)) (hf (by simp))

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonLiftedCochain
section
namespace OAI

/-! Oriented cochains on the literal lifted triangulation, retaining all
independent sheet labels. Negative edges use the reverse initial sheet. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G)
  (w : G × E → B) (diag outer apex : G → P.Position → B)

def graphCochain (g : G) : GraphVertex (V := V) (E := E) → GraphVertex (V := V) (E := E) → B
  | .inr (e,a), .inr (f,b) => if e = f ∧ a ≠ b then
      if a then w (g,e) else -w (g*(v e)⁻¹,e) else 0
  | _,_ => 0

def liftedCochain (g : G) : P.Vertex → P.Vertex → B
  | .inl a, .inl b => graphCochain v w g a b
  | .inr (.inr q), .inl b => if P.graph b = P.base (P.next q) then diag g q else 0
  | .inl a, .inr (.inr q) =>
      if P.graph a = P.base (P.next q) then -diag (g*(P.segment v q)⁻¹) q else 0
  | .inr (.inr q), .inr (.inr r) =>
      if r = P.next q then outer g q else if q = P.next r then -outer (g*(P.segment v r)⁻¹) r else 0
  | .inr (.inl c), .inr (.inr q) => if c = q.1 then apex g q else 0
  | .inr (.inr q), .inr (.inl c) => if c = q.1 then -apex (g*(P.cornerOffset v q)⁻¹) q else 0
  | _,_ => 0

omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma graphCochain_reverse (g : G) (a b : GraphVertex (V := V) (E := E)) :
    graphCochain v w (g*graphValue v a b) b a = -graphCochain v w g a b := by
  rcases a with a|⟨e,a⟩ <;> rcases b with b|⟨f,b⟩ <;> try simp [graphCochain,graphValue]
  by_cases he : e = f
  · subst f
    cases a <;> cases b <;> simp [signed,mul_assoc]
  · simp [he,Ne.symm he]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_self (g : G) (a : P.Vertex) : P.liftedCochain v w diag outer apex g a a = 0 := by
  rcases a with a|(c|q)
  · rcases a with a|⟨e,b⟩ <;> simp [liftedCochain,graphCochain]
  · rfl
  · simp [liftedCochain,Ne.symm (P.next_ne q)]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma liftedCochain_reverse (g : G) (a b : P.Vertex) :
    P.liftedCochain v w diag outer apex (g*P.value v a b) b a =
      -P.liftedCochain v w diag outer apex g a b := by
  rcases a with a|(c|q) <;> rcases b with b|(d|r)
  · exact graphCochain_reverse v w g a b
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp [liftedCochain]
  · simp [liftedCochain]
  · simp only [liftedCochain,value]
    split_ifs <;> simp [mul_assoc]
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · simp only [liftedCochain,value]
    split_ifs <;> simp
  · by_cases hr : r = P.next q
    · subst r
      simp [liftedCochain,value,Ne.symm (P.next_next_ne q),mul_assoc]
    · by_cases hq : q = P.next r
      · subst q
        simp [liftedCochain,value,hr]
      · simp [liftedCochain,hr,hq]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_base (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base q) = 0 := by
  obtain ⟨b,hb⟩ := P.base_graph q
  have hn := P.base_ne_next q
  rw [hb] at hn ⊢
  simp [liftedCochain,hn]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_nextbase (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.base (P.next q)) = diag g q := by
  obtain ⟨b,hb⟩ := P.base_graph (P.next q)
  rw [hb]
  simp [liftedCochain,hb]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_next (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.outer (P.next q)) = outer g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_apex_outer (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.apex q.1) (P.outer q) = apex g q := by
  simp [liftedCochain]
omit [Fintype V] [Fintype E] [Fintype C] in
lemma cochain_outer_apex (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.outer q) (P.apex q.1) = -apex (g*(P.cornerOffset v q)⁻¹) q := by
  simp [liftedCochain]

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonCornerPrimitive
section
namespace OAI

section


/-! Explicit cyclic antiderivatives for the literal threefold-subdivided
polygon corners. This retains the actual constructor `Position`. -/
noncomputable section
namespace HyperbolicObstruction.FinitePolygonModel.Data
open CyclicTriangleBoundary
variable {V E C B : Type*} [AddCommGroup B]
  (P : Data V E C)

def cornerPrimitive (f : P.Position → B) (q : P.Position) : B :=
  cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨q.1,(i,j)⟩) q.2.1 -
    ∑ j ∈ Finset.Iio q.2.2, f ⟨q.1,(q.2.1,j)⟩

lemma cornerPrimitive_difference (f : P.Position → B)
    (hf : ∀ c, ∑ i : Fin (P.size c), ∑ j : Fin 3, f ⟨c,(i,j)⟩ = 0)
    (q : P.Position) : P.cornerPrimitive f q - P.cornerPrimitive f (P.next q) = f q := by
  have h0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 3) = {0} := by decide
  have h2 : Finset.Iio (2 : Fin 3) = {0,1} := by decide
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h0,h1]
  · simp [cornerPrimitive,next,Fin.sum_univ_succ,h1,h2]
  · have hh := cyclePrimitive_difference (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (hf c) i
    simp only [cornerPrimitive]
    change (cyclePrimitive _ i - ∑ j ∈ Finset.Iio (2 : Fin 3), f ⟨c,(i,j)⟩) -
      (cyclePrimitive _ (finRotate (P.size c) i) - ∑ j ∈ Finset.Iio (0 : Fin 3), f ⟨c,(finRotate (P.size c) i,j)⟩) = f ⟨c,(i,2)⟩
    rw [h2,h0,Finset.sum_empty,sub_zero,Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    calc _ = (cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) i -
        cyclePrimitive (fun i => ∑ j : Fin 3, f ⟨c,(i,j)⟩) (finRotate (P.size c) i)) -
        (f ⟨c,(i,0)⟩ + f ⟨c,(i,1)⟩) := by abel
      _ = _ := by
        rw [hh]
        simp only [Fin.sum_univ_three]
        abel

end HyperbolicObstruction.FinitePolygonModel.Data
end
end

section

end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PolygonTriangleCochains
section
namespace OAI

/-! Cochain extension with literal initial-sheet coordinates for every collar
triangle. Its only algebraic input is the precise polygon boundary equation. -/
noncomputable section

namespace HyperbolicObstruction.FinitePolygonModel.Data
variable {V E C G B : Type*}
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G] [AddCommGroup B]
  (P : Data V E C) (v : E → G) (w : G × E → B)

def signedCochain (g : G) (e : E × Bool) : B :=
  if e.2 then w (g,e.1) else -w (g*(v e.1)⁻¹,e.1)
def segmentCochain (g : G) (q : P.Position) : B :=
  if q.2.2.val = 1 then signedCochain v w g (P.side q.1 q.2.1) else 0

lemma cochain_base_next (diag outer apex : G → P.Position → B) (g : G) (q : P.Position) :
    P.liftedCochain v w diag outer apex g (P.base q) (P.base (P.next q)) = P.segmentCochain v w g q := by
  rw [P.base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> cases hb : (P.side c i).2 <;>
    simp [base,dartStart,liftedCochain,graphCochain,segmentCochain,signedCochain,hb]

variable (T : G → P.Position → Fin 3 → B)
def triangleWeight (g : G) (q : P.Position) : B := T g q 0 - T g q 1 + T g q 2

def correctionDiagonal (g : G) (q : P.Position) : B := P.segmentCochain v w g q - T g q 0
def correctionOuter (g : G) (q : P.Position) : B := P.correctionDiagonal v w T g q + T g q 1
def correctionIncrement (d : G) (q : P.Position) : B :=
  P.triangleWeight T (d*P.cornerOffset v q) q - P.segmentCochain v w (d*P.cornerOffset v q) q

def correctionApex (d : G) (q : P.Position) : B := P.cornerPrimitive (P.correctionIncrement v w T d) q

def triangleCochain (g : G) (a b : P.Vertex) : B := P.liftedCochain v w
  (P.correctionDiagonal v w T) (P.correctionOuter v w T) (P.correctionApex v w T) g a b

variable (hc : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1)
variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain v w (d*((List.ofFn (fun i => signed v (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight T (d*P.cornerOffset v ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hw in
lemma correctionIncrement_sum (d : G) (c : C) :
    ∑ i : Fin (P.size c), ∑ j : Fin 3, P.correctionIncrement v w T d ⟨c,(i,j)⟩ = 0 := by
  simp only [correctionIncrement,Finset.sum_sub_distrib]
  rw [←hw d c]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  simp [Fin.sum_univ_three,segmentCochain,cornerOffset]

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
include hc hw in
lemma correctionApex_difference (g : G) (q : P.Position) :
    P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
      P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q) =
      P.triangleWeight T g q - P.segmentCochain v w g q := by
  have he : (g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹ = g*(P.cornerOffset v q)⁻¹ := by
    rw [P.cornerOffset_next v hc]
    group
  rw [he,correctionApex,correctionApex,P.cornerPrimitive_difference _
    (P.correctionIncrement_sum v w T hw (g*(P.cornerOffset v q)⁻¹))]
  simp [correctionIncrement,mul_assoc]

include hc hw in
/-- Values on the three LITERAL oriented triangle boundaries. The second
collar orientation uses a plus rather than silently sharing the polygon sign. -/
theorem triangleCochain_coboundary (g : G) (q : P.Position) :
    (P.triangleCochain v w T g (P.outer q) (P.base q) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.base q)) (P.base q) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 0) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.base (P.next q)) -
      P.triangleCochain v w T g (P.outer q) (P.base (P.next q)) = T g q 1) ∧
    (P.triangleCochain v w T g (P.outer q) (P.outer (P.next q)) +
      P.triangleCochain v w T (g*P.value v (P.outer q) (P.outer (P.next q))) (P.outer (P.next q)) (P.apex q.1) -
      P.triangleCochain v w T g (P.outer q) (P.apex q.1) = T g q 2) := by
  simp only [triangleCochain,P.cochain_outer_base,P.cochain_base_next,P.cochain_outer_nextbase,
    P.cochain_outer_next,P.value_outer_base,P.value_outer_next,mul_one,zero_add,add_zero]
  constructor
  · unfold correctionDiagonal; abel
  constructor
  · unfold correctionOuter; abel
  · have hn : (P.next q).1 = q.1 := rfl
    rw [←hn,P.cochain_outer_apex,hn,P.cochain_outer_apex]
    have hh := P.correctionApex_difference v w T hc hw g q
    rw [←sub_eq_add_neg,sub_neg_eq_add]
    calc _ = P.correctionOuter v w T g q +
        (P.correctionApex v w T (g*(P.cornerOffset v q)⁻¹) q -
          P.correctionApex v w T ((g*P.segment v q)*(P.cornerOffset v (P.next q))⁻¹) (P.next q)) := by abel
      _ = T g q 2 := by rw [hh]; unfold correctionOuter correctionDiagonal triangleWeight; abel

end HyperbolicObstruction.FinitePolygonModel.Data
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SquareBoundaryExtension
section
namespace OAI

/-! Four actual edge homotopies extend a square homotopy, with their literal
boundary formulas retained. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.SquareBoundaryExtension
attribute [local instance] Classical.propDecidable
variable {X : Type*} [TopologicalSpace X]

def endpoint (b : Bool) : I := if b then 1 else 0
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

def face (q : Fin 2 × Bool) : Set (I × Cube.boundary (Fin 2)) :=
  {tx | tx.2.val q.1 = endpoint q.2}

lemma face_closed (q : Fin 2 × Bool) : IsClosed (face q) :=
  isClosed_eq ((continuous_apply q.1).comp (continuous_subtype_val.comp continuous_snd))
    continuous_const
lemma face_cover : ⋃ q, face q = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨t,z⟩
  obtain ⟨i,hi|hi⟩ := z.property
  · exact Set.mem_iUnion.mpr ⟨(i,false),hi⟩
  · exact Set.mem_iUnion.mpr ⟨(i,true),hi⟩

structure Data where
  side : (Fin 2 × Bool) → C(I × I,X)
  corner : ∀ t b c, side (0,b) (t,endpoint c) = side (1,c) (t,endpoint b)

namespace Data
variable (D : Data (X := X))

def onFace (q : Fin 2 × Bool) : C(face q,X) where
  toFun tx := D.side q (tx.val.1,tx.val.2.val (other q.1))
  continuous_toFun := (D.side q).continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply (other q.1)).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))

lemma agree : ∀ i j x (hi : x ∈ face i) (hj : x ∈ face j),
    D.onFace i ⟨x,hi⟩ = D.onFace j ⟨x,hj⟩ := by
  rintro ⟨i,b⟩ ⟨j,c⟩ ⟨t,z⟩ hi hj
  change z.val i = endpoint b at hi
  change z.val j = endpoint c at hj
  change D.side (i,b) (t,z.val (other i)) = D.side (j,c) (t,z.val (other j))
  by_cases hij : i = j
  · subst j
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all [endpoint]
    subst c
    rfl
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change D.side (0,b) (t,z.val 1) = D.side (1,c) (t,z.val 0)
      change z.val 0 = endpoint b at hi
      change z.val 1 = endpoint c at hj
      rw [hi,hj]
      exact D.corner t b c
    · change D.side (1,b) (t,z.val 0) = D.side (0,c) (t,z.val 1)
      change z.val 1 = endpoint b at hi
      change z.val 0 = endpoint c at hj
      rw [hi,hj]
      exact (D.corner t c b).symm
    · exact (hij rfl).elim

def boundary : C(I × Cube.boundary (Fin 2),X) :=
  ClosedCoverGluing.glue face D.onFace D.agree face_cover face_closed (locallyFinite_of_finite _)

lemma boundary_eq (q : Fin 2 × Bool) (t : I) (z : Cube.boundary (Fin 2))
    (hz : z.val q.1 = endpoint q.2) :
    D.boundary (t,z) = D.side q (t,z.val (other q.1)) :=
  ClosedCoverGluing.glue_eq _ _ _ _ _ _ q (t,z) hz

variable (f : C(Fin 2 → I,X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f z)

include hf in
lemma boundary_initial (z : Cube.boundary (Fin 2)) : D.boundary (0,z) = f z := by
  obtain ⟨i,hi|hi⟩ := z.property
  · rw [D.boundary_eq (i,false) 0 z hi]
    exact hf (i,false) z hi
  · rw [D.boundary_eq (i,true) 0 z hi]
    exact hf (i,true) z hi

/-- The complete square prism is extended, not merely its boundary class. -/
def extend : C(I × (Fin 2 → I),X) :=
  CubicalHomotopyExtension.extend f D.boundary (D.boundary_initial f hf)

lemma extend_initial (z : Fin 2 → I) : D.extend f hf (0,z) = f z :=
  CubicalHomotopyExtension.extend_bottom _ _ _ z
lemma extend_edge (q : Fin 2 × Bool) (t : I) (z : Fin 2 → I)
    (hz : z q.1 = endpoint q.2) :
    D.extend f hf (t,z) = D.side q (t,z (other q.1)) := by
  have hb : z ∈ Cube.boundary (Fin 2) := by
    refine ⟨q.1,?_⟩
    cases q.2 <;> simp_all [endpoint]
  exact (CubicalHomotopyExtension.extend_side _ _ _ t ⟨z,hb⟩).trans (D.boundary_eq q t ⟨z,hb⟩ hz)

end Data
end HyperbolicObstruction.SquareBoundaryExtension
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.TriangleHomotopyExtension
section
namespace OAI

/-! Exact homotopy extension on a genuine closed triangle, retaining all
three side tracks and collapsing the fourth square side throughout. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.TriangleHomotopyExtension
open TriangleSquare SquareBoundaryExtension
variable {X : Type*} [TopologicalSpace X]

def pairCube : C((Fin 2 → I),I × I) := ⟨Homeomorph.finTwoArrow,Homeomorph.finTwoArrow.continuous⟩
def cubePair : C(I × I,(Fin 2 → I)) := ⟨Homeomorph.finTwoArrow.symm,Homeomorph.finTwoArrow.symm.continuous⟩

variable (f : C(Triangle,X)) (D : Data (X := X))
  (hf : ∀ q (z : Fin 2 → I), z q.1 = endpoint q.2 →
    D.side q (0,z (other q.1)) = f (quotient (pairCube z)))
  (ht : ∀ t s, D.side (1,true) (t,s) = D.side (1,true) (t,0))

def square : C(I × (I × I),X) :=
  (D.extend (f.comp (quotient.comp pairCube)) hf).comp
    ((ContinuousMap.id I).prodMap cubePair)

lemma square_edge (q : Fin 2 × Bool) (t : I) (z : I × I)
    (hz : cubePair z q.1 = endpoint q.2) :
    square f D hf (t,z) = D.side q (t,cubePair z (other q.1)) :=
  D.extend_edge _ hf q t (cubePair z) hz

lemma square_initial (z : I × I) : square f D hf (0,z) = f (quotient z) := by
  change D.extend _ hf (0,cubePair z) = _
  rw [D.extend_initial]
  rfl

lemma square_top (t s : I) : square f D hf (t,(s,1)) = D.side (1,true) (t,s) :=
  square_edge f D hf (1,true) t (s,1) rfl

include ht in
lemma square_top_const (t s : I) : square f D hf (t,(s,1)) = square f D hf (t,(0,1)) := by
  rw [square_top,square_top,ht]

def extend : C(I × Triangle,X) := TriangleSquare.descend (square f D hf) (square_top_const f D hf ht)

lemma extend_square (t : I) (z : I × I) : extend f D hf ht (t,quotient z) = square f D hf (t,z) :=
  TriangleSquare.descend_quotient _ _ t z

lemma extend_initial (z : Triangle) : extend f D hf ht (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  rw [extend_square,square_initial]
lemma extend_bottom (t s : I) : extend f D hf ht (t,quotient (s,0)) = D.side (1,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (1,false) t (s,0) rfl
lemma extend_left (t s : I) : extend f D hf ht (t,quotient (0,s)) = D.side (0,false) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,false) t (0,s) rfl
lemma extend_right (t s : I) : extend f D hf ht (t,quotient (1,s)) = D.side (0,true) (t,s) := by
  rw [extend_square]
  exact square_edge f D hf (0,true) t (1,s) rfl
lemma extend_top (t s : I) : extend f D hf ht (t,quotient (s,1)) = D.side (1,true) (t,s) := by
  rw [extend_square,square_top]

end HyperbolicObstruction.TriangleHomotopyExtension
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.BasedTriangleContraction
section
namespace OAI

/-! The actual triangular pi2 obstruction has a literal contracting prism
when the three oriented edge corrections have the prescribed coboundary. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.BasedTriangleContraction
open TriangleSquare HSpacePathObstruction
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => Path.refl b
variable (f : C(Triangle,X))
  (hb : ∀ s, f (quotient (s,0)) = b)
  (hl : ∀ s, f (quotient (0,s)) = b)
  (hr : ∀ s, f (quotient (1,s)) = b)

include hr in
lemma top_const (s : I) : f (quotient (s,1)) = b := by
  rw [quotient_one,←quotient_one (1 : I)]
  exact hr 1

def theta : FundamentalGroup (Path b b) e :=
  BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    (Path.refl e) (Path.refl e) (Path.refl e) (Path.refl e)

variable (u01 u02 u12 : Path (Path.refl b) (Path.refl b))
  (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12)

lemma corrected_zero (hu : loopClass u02 * theta b f hb hl hr = loopClass u01 * loopClass u12) :
    BasedSquareContraction.faceObstruction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
      ((Path.refl e).trans u01) ((Path.refl e).trans u02)
      ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e)) = 1 := by
  unfold BasedSquareContraction.faceObstruction
  rw [correction]
  have he : loopClass (Path.refl e) = 1 := rfl
  rw [he,mul_one]
  change (loopClass u02 * theta b f hb hl hr) * (loopClass u01 * loopClass u12)⁻¹ = 1
  rw [hu,mul_inv_cancel]

def square : C(I × (I × I),X) :=
  BasedSquareContraction.contraction b (p:=e) (q:=e) (r:=e) (s:=e) (f.comp quotient) hb hl hr (top_const b f hr)
    ((Path.refl e).trans u01) ((Path.refl e).trans u02)
    ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
    (corrected_zero b f hb hl hr u01 u02 u12 hu)

lemma square_top (t s : I) : square b f hb hl hr u01 u02 u12 hu (t,(s,1)) = b := by
  calc
    _ = ((Path.refl e).trans (Path.refl e)) t s :=
      BasedSquareContraction.contraction_top b (p := e) (q := e) (r := e) (s := e)
        (f.comp quotient) hb hl hr (top_const b f hr)
        ((Path.refl e).trans u01) ((Path.refl e).trans u02)
        ((Path.refl e).trans u12) ((Path.refl e).trans (Path.refl e))
        (corrected_zero b f hb hl hr u01 u02 u12 hu) t s
    _ = b := congrArg (fun p : Path e e => p t s) Path.refl_trans_refl

def contraction : C(I × Triangle,X) := TriangleSquare.descend
  (square b f hb hl hr u01 u02 u12 hu)
  (fun t s => (square_top b f hb hl hr u01 u02 u12 hu t s).trans
    (square_top b f hb hl hr u01 u02 u12 hu t 0).symm)

lemma contraction_initial (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (0,z) = f z := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_initial _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_final (z : Triangle) : contraction b f hb hl hr u01 u02 u12 hu (1,z) = b := by
  obtain ⟨z,rfl⟩ := quotient_surjective z
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_final _ _ _ _ _ _ _ _ _ _ _ z
lemma contraction_bottom (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (s,0)) = ((Path.refl e).trans u01) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_bottom _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_left (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (0,s)) = ((Path.refl e).trans u02) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_left _ _ _ _ _ _ _ _ _ _ _ t s
lemma contraction_right (t s : I) :
    contraction b f hb hl hr u01 u02 u12 hu (t,quotient (1,s)) = ((Path.refl e).trans u12) t s := by
  unfold contraction
  rw [TriangleSquare.descend_quotient]
  exact BasedSquareContraction.contraction_right _ _ _ _ _ _ _ _ _ _ _ t s

end HyperbolicObstruction.BasedTriangleContraction
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.LoopSpaceReversal
section
namespace OAI

/-! Reversing the spatial coordinate of an actual two-loop negates its genuine
fundamental class in the compact-open loop space. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.LoopSpaceReversal
variable {X : Type*} [TopologicalSpace X] (b : X)
local notation "e" => (Path.refl b)
local notation "Q" => Path.Homotopic.Quotient.mk

def reverse (u : Path e e) : Path e e :=
  (u.map Path.continuous_symm).cast Path.refl_symm.symm Path.refl_symm.symm

@[simp] lemma reverse_apply (u : Path e e) (t s : I) : reverse b u t s = u t (unitInterval.symm s) := rfl

/-- The cancellation homotopy is continuous jointly in both parameters and
in the loop itself. -/
def cancel (u : Path e e) : (Path.refl e).Homotopy
    (HSpaceFundamental.combinePath u (reverse b u)) where
  toFun tx := (Path.Homotopy.reflTransSymm (u tx.2)).eval tx.1
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous (fun z : (I × I) × I =>
      u z.1.2 ⟨Path.Homotopy.reflTransSymmAux (z.1.1,z.2),
        Path.Homotopy.reflTransSymmAux_mem_I (z.1.1,z.2)⟩)
    exact (Path.continuous_uncurry_iff.mpr u.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((Path.Homotopy.continuous_reflTransSymmAux.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).subtype_mk _)))
  map_zero_left := by intro t; ext s; simp [Path.Homotopy.reflTransSymm]
  map_one_left := by
    intro t
    change (Path.Homotopy.reflTransSymm (u t)).eval 1 = _
    rw [Path.Homotopy.eval_one]
    rfl
  prop' := by
    intro t s hs
    rcases hs with hs|hs
    · subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl
    · simp only [Set.mem_singleton_iff] at hs
      subst s; ext r; simp [Path.Homotopy.reflTransSymm]; rfl

lemma reverse_class (u : Path e e) :
    HSpacePathObstruction.loopClass (reverse b u) = (HSpacePathObstruction.loopClass u)⁻¹ := by
  have hh := Path.Homotopic.Quotient.eq.mpr (Nonempty.intro (cancel b u))
  have hz : HSpacePathObstruction.loopClass u * HSpacePathObstruction.loopClass (reverse b u) = 1 := by
    rw [←HSpacePathObstruction.loopClass_combine]
    exact hh.symm
  exact eq_inv_of_mul_eq_one_right hz

end HyperbolicObstruction.LoopSpaceReversal
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.SeparatorGrouping
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Convert the connected-remainder formulation into the literal three
regions required by the recursive partition theorem. -/
theorem label_of_component_separator (G : SimpleGraph V) (U S : Finset V)
    (hSU : S ⊆ U)
    (hsep : ∀ W : Finset V, W ⊆ U → Disjoint W S →
      (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    ∃ t : V → Fin 3, region U t 0 = S ∧
      3*(region U t 1).card ≤ 2*U.card ∧
      3*(region U t 2).card ≤ 2*U.card ∧
      ∀ x ∈ region U t 1, ∀ y ∈ region U t 2, ¬G.Adj x y := by
  classical
  let R := U \ S
  let H := G.induce (R : Set V)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let color : V → Option H.ConnectedComponent := fun v =>
    if hv : v ∈ R then some (H.connectedComponentMk ⟨v,hv⟩) else none
  have hcolor (v : V) (hv : v ∈ R) : color v = some (H.connectedComponentMk ⟨v,hv⟩) :=
    dite_eq_left hv
  let fiber := fun i => R.filter (fun v => color v = i)
  have htotal : ∑ i, (fiber i).card ≤ U.card := by
    have he := Finset.sum_card_fiberwise_eq_card_filter R
      (Finset.univ : Finset (Option H.ConnectedComponent)) color
    simp only [Finset.mem_univ,Finset.filter_true] at he
    exact he.le.trans (Finset.card_le_card Finset.sdiff_subset)
  have hblock : ∀ i, 2*(fiber i).card ≤ U.card := by
    intro i
    have hsub : fiber i ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint (fiber i) S := by
      apply Finset.disjoint_left.mpr
      intro v hv hvs
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvs
    cases i with
    | none =>
      have he : fiber none = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1
        have hn := (Finset.mem_filter.mp hv).2
        rw [hcolor v hvR] at hn
        cases hn
      simp [he]
    | some c =>
      apply hsep _ hsub hdisj
      let g : c.toSimpleGraph →g G.induce (fiber (some c) : Set V) := {
        toFun := fun v => ⟨v.val.val,Finset.mem_filter.mpr ⟨v.val.property,by
          rw [hcolor _ v.val.property]
          exact congrArg some v.property⟩⟩
        map_rel' := fun h => h }
      apply c.connected_toSimpleGraph.preconnected.map g
      intro v
      have hvR := (Finset.mem_filter.mp v.property).1
      have hvC := (Finset.mem_filter.mp v.property).2
      rw [hcolor v.val hvR] at hvC
      exact ⟨⟨⟨v.val,hvR⟩,Option.some.inj hvC⟩,Subtype.ext rfl⟩
  obtain ⟨A,hA,hAc⟩ := balanced_grouping (fun i => (fiber i).card) U.card htotal hblock
  let t : V → Fin 3 := fun v => if v ∈ S then 0 else if color v ∈ A then 1 else 2
  have hzero : region U t 0 = S := by
    ext v
    simp only [mem_region,t]
    by_cases hs : v ∈ S
    · simp [hs,hSU hs]
    · by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hone : region U t 1 = R.filter (fun v => color v ∈ A) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have htwo : region U t 2 = R.filter (fun v => color v ∈ Aᶜ) := by
    ext v
    simp only [mem_region,Finset.mem_filter,Finset.mem_sdiff,t,R,Finset.mem_compl]
    by_cases hs : v ∈ S <;> by_cases hc : color v ∈ A <;> simp [hs,hc]
  have hcardA := Finset.sum_card_fiberwise_eq_card_filter R A color
  have hcardAc := Finset.sum_card_fiberwise_eq_card_filter R Aᶜ color
  refine ⟨t,hzero,?_,?_,?_⟩
  · rw [hone,← hcardA]
    exact hA
  · rw [htwo,← hcardAc]
    exact hAc
  · intro x hx y hy hadj
    rw [hone] at hx
    rw [htwo] at hy
    obtain ⟨hxR,hxA⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR,hyA⟩ := Finset.mem_filter.mp hy
    have he : color x = color y := by
      rw [hcolor x hxR,hcolor y hyR]
      exact congrArg some (ConnectedComponent.sound (show H.Reachable ⟨x,hxR⟩ ⟨y,hyR⟩ from
        (show H.Adj ⟨x,hxR⟩ ⟨y,hyR⟩ from hadj).reachable))
    rw [← he] at hyA
    exact Finset.mem_compl.mp hyA hxA

/-- A uniform sqrt component-separator theorem supplies the exact recursive
separator interface, with no factor depending on the carrier or graph. -/
theorem balanced_separators_of_component_separators (G : SimpleGraph V) (c : ℕ)
    (h : ∀ U : Finset V, ∃ S : Finset V, S ⊆ U ∧ S.card ≤ c*Nat.sqrt U.card ∧
      ∀ W : Finset V, W ⊆ U → Disjoint W S →
        (G.induce (W : Set V)).Preconnected → 2*W.card ≤ U.card) :
    HasBalancedSeparators G c := by
  intro U
  obtain ⟨S,hSU,hSc,hsep⟩ := h U
  obtain ⟨t,ht,h1,h2,hno⟩ := label_of_component_separator G U S hSU hsep
  refine ⟨t,?_,h1,h2,hno⟩
  rw [ht]
  have hroot : (Nat.sqrt U.card : ℝ) ≤ Real.sqrt U.card := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have hh := Nat.sqrt_le U.card
    norm_cast
    simpa only [pow_two] using hh
  have hh : (S.card : ℝ) ≤ (c : ℝ)*(Nat.sqrt U.card : ℝ) := by exact_mod_cast hSc
  exact hh.trans (mul_le_mul_of_nonneg_left hroot (by positivity))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.ConeData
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
namespace HyperbolicObstruction
open Filter Topology

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- The constructed completed tangent cone is CAT(0). -/
theorem catZero : CATZero (TangentCone h o) :=
  catZero_of_midpoints (coneMid h o) (coneMid_left h o) (coneMid_cn h o)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

/-- Two-vector affine combinations in a metric cone agree with its metric
segments; associativity has not been assumed. -/
theorem segment_eq_add_scale (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CATZero.segment h x y t = T.add h (T.scale (1 - t) x) (T.scale t y) := by
  let z := T.add h (T.scale (1 - t) x) (T.scale t y)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hn := T.normSq_add h (T.scale (1 - t) x) (T.scale t y)
  rw [T.normSq_scale ht', T.normSq_scale ht.1, T.pairing_scale ht' ht.1] at hn
  have hpx := T.pairing_add h x (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self] at hpx
  have hpy := T.pairing_add h y (T.scale (1 - t) x) (T.scale t y)
  rw [T.pairing_scale_right ht', T.pairing_scale_right ht.1, T.pairing_self,
    T.pairing_comm y x] at hpy
  have hxz := T.dist_sq x z
  have hyz := T.dist_sq y z
  have hxy := T.dist_sq x y
  change T.normSq z = _ at hn
  change _ ≤ T.pairing x z at hpx
  change _ ≤ T.pairing y z at hpy
  have hx : dist x z ≤ t * dist x y := by
    nlinarith [mul_nonneg ht.1 (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := x) (y := z)]
  have hy : dist z y ≤ (1 - t) * dist x y := by
    rw [dist_comm]
    nlinarith [mul_nonneg ht' (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := y) (y := z)]
  have htri := dist_triangle x z y
  symm
  exact CATZero.eq_segment_of_dist h ht (by linarith) (by linarith)

theorem parallel_scale {c d x : X} (hx : T.Parallel c d x) {r : ℝ} (hr : 0 ≤ r) :
    T.Parallel c d (T.scale r x) := by
  unfold Parallel at hx ⊢
  rw [T.pairing_scale_right hr, T.pairing_scale_right hr]
  nlinarith

/-- Distance between opposite translations of one point in the parallel set. -/
theorem dist_opposite_translates_sq (h : CATZero X) {c d x : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (T.translate h c r x) (T.translate h d s x) ^ 2 =
      (r + s) ^ 2 * T.normSq c := by
  have hpx := T.parallel_translate h hop hx hr
  have hp := T.pairing_translate h hop.symm hpx.symm hx.symm hs
  rw [T.pairing_comm (T.translate h c r x) x, T.pairing_translate_base h c x hr] at hp
  have ha := T.pairing_translate_axis h c x hr
  unfold Parallel at hx hpx
  rw [T.dist_sq, T.normSq_translate h c x hr, T.normSq_translate h d x hs, hp, ← hop.1]
  nlinarith

theorem dist_opposite_segments_sq (h : CATZero X) {c d x : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (CATZero.segment h x c t) (CATZero.segment h x d t) ^ 2 = t ^ 2 * dist c d ^ 2 := by
  rw [T.segment_eq_add_scale h x c ht, T.segment_eq_add_scale h x d ht]
  change dist (T.translate h c t (T.scale (1 - t) x))
    (T.translate h d t (T.scale (1 - t) x)) ^ 2 = _
  rw [T.dist_opposite_translates_sq h hop (T.parallel_scale hx (sub_nonneg.mpr ht.2)) ht.1 ht.1,
    T.dist_sq c d, hop.2, ← hop.1]
  ring

end ConeData

namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- Restricting a chosen CAT(0) segment gives the chosen segment, including
reversed subsegments. -/
theorem segment_between (h : CATZero X) (x y : X) {s u t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h (segment h x y s) (segment h x y u) t =
      segment h x y ((1 - t) * s + t * u) := by
  have hm : (1 - t) * s + t * u ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) (mul_nonneg ht.1 hu.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ht.1 (sub_nonneg.mpr hu.2)]
  symm
  apply eq_segment_of_dist h ht
  · rw [(segment_spec h x y).2.2 s hs _ hm, (segment_spec h x y).2.2 s hs u hu]
    rw [show s - ((1 - t) * s + t * u) = t * (s - u) by ring, abs_mul,
      abs_of_nonneg ht.1]
    ring
  · rw [(segment_spec h x y).2.2 _ hm u hu, (segment_spec h x y).2.2 s hs u hu]
    rw [show (1 - t) * s + t * u - u = (1 - t) * (s - u) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- A nonexpanding map that preserves one endpoint distance preserves the
whole parametrized segment between those endpoints. -/
theorem map_segment_of_dist {Y : Type*} [MetricSpace Y] (hX : CATZero X) (hY : CATZero Y)
    (f : X → Y) (hf : ∀ a b, dist (f a) (f b) ≤ dist a b)
    (x y : X) (hxy : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (segment hX x y t) = segment hY (f x) (f y) t := by
  have hx := hf x (segment hX x y t)
  have hy := hf (segment hX x y t) y
  rw [segment_left hX x y ht, ← hxy] at hx
  rw [segment_right hX x y ht, ← hxy] at hy
  have htri := dist_triangle (f x) (f (segment hX x y t)) (f y)
  exact eq_segment_of_dist hY ht (by linarith) (by linarith)

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

/-- The log based at any point of a segment is distance preserving on that
segment, including pairs lying on opposite sides of the basepoint. -/
theorem log_dist_on_segment (x y : X) {v s u : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    dist (log h (CATZero.segment h x y v) (CATZero.segment h x y s))
      (log h (CATZero.segment h x y v) (CATZero.segment h x y u)) =
        dist (CATZero.segment h x y s) (CATZero.segment h x y u) := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h (CATZero.segment h x y v)
    (CATZero.segment h x y s) (CATZero.segment h x y u) (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, CATZero.segment_between h x y hv hs ⟨ht0.le, ht1⟩,
    CATZero.segment_between h x y hv hu ⟨ht0.le, ht1⟩]
  have hv' (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (1 - t) * v + t * a ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hv.1) (mul_nonneg ht0.le ha.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hv.2),
        mul_nonneg ht0.le (sub_nonneg.mpr ha.2)]
  rw [(CATZero.segment_spec h x y).2.2 _ (hv' s hs) _ (hv' u hu),
    (CATZero.segment_spec h x y).2.2 s hs u hu,
    show (1 - t) * v + t * s - ((1 - t) * v + t * u) = t * (s - u) by ring,
    abs_mul, abs_of_pos ht0]
  field_simp

theorem log_dist_mid_endpoints (x y : X) :
    dist (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) = dist x y := by
  have he := log_dist_on_segment h x y
    (v := 1 / 2) (s := 0) (u := 1) (by norm_num) (by norm_num) (by norm_num)
  change dist (log h (CATZero.mid h x y) (CATZero.segment h x y 0))
    (log h (CATZero.mid h x y) (CATZero.segment h x y 1)) =
      dist (CATZero.segment h x y 0) (CATZero.segment h x y 1) at he
  rw [(CATZero.segment_spec h x y).1, (CATZero.segment_spec h x y).2.1] at he
  exact he

theorem opposite_mid_logs (x y : X) :
    (coneData h (CATZero.mid h x y)).Opposite
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y) := by
  constructor
  · rw [normSq_log, normSq_log, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
  · unfold ConeData.pairing
    rw [normSq_log, normSq_log, log_dist_mid_endpoints, CATZero.dist_mid_right,
      dist_comm (CATZero.mid h x y) x, CATZero.dist_left_mid]
    ring

theorem pairing_log_ge (o x y : X) :
    (dist o x ^ 2 + dist o y ^ 2 - dist x y ^ 2) / 2 ≤
      (coneData h o).pairing (log h o x) (log h o y) := by
  have hd := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_log_le h o x y)
  unfold ConeData.pairing
  rw [normSq_log, normSq_log]
  linarith

/-- Equality in the original midpoint CN comparison puts the opposite
endpoint logs and the third log in their common parallel set, and the log
preserves both remaining triangle sides. -/
theorem midpoint_equality_parallel (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    (coneData h (CATZero.mid h x y)).Parallel
      (log h (CATZero.mid h x y) x) (log h (CATZero.mid h x y) y)
        (log h (CATZero.mid h x y) o) ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) x) = dist o x ∧
    dist (log h (CATZero.mid h x y) o) (log h (CATZero.mid h x y) y) = dist o y := by
  let m := CATZero.mid h x y
  let T := coneData h m
  let H := catZero h m
  have hop := opposite_mid_logs h x y
  have hc := T.opposite_pairing H hop (log h m o)
  have hx := pairing_log_ge h m x o
  have hy := pairing_log_ge h m y o
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]; exact CATZero.dist_left_mid h x y
  have hmy : dist m y = dist x y / 2 := CATZero.dist_mid_right h x y
  have hmo : dist m o ^ 2 = (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4 := by
    rwa [dist_comm] at heq
  rw [hmx, hmo, dist_comm x o] at hx
  rw [hmy, hmo, dist_comm y o] at hy
  have hpar : T.Parallel (log h m x) (log h m y) (log h m o) := by
    unfold ConeData.Parallel
    dsimp only [T] at hc ⊢
    linarith
  refine ⟨hpar, ?_, ?_⟩
  · have hd := T.dist_sq (log h m x) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmx, hmo, dist_comm (log h m x) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m x), dist_nonneg (x := o) (y := x)]
  · have hd := T.dist_sq (log h m y) (log h m o)
    dsimp only [T] at hd
    rw [normSq_log, normSq_log, hmy, hmo, dist_comm (log h m y) (log h m o)] at hd
    nlinarith [dist_nonneg (x := log h m o) (y := log h m y), dist_nonneg (x := o) (y := y)]

/-- The radial distance consequence of flat-triangle rigidity, proved via the
parallel set of the opposite logs at the midpoint. -/
theorem radial_distance_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (CATZero.segment h o x t) (CATZero.segment h o y t) = t * dist x y := by
  obtain ⟨hpar, hx, hy⟩ := midpoint_equality_parallel h o x y heq
  let m := CATZero.mid h x y
  let T := coneData h m
  let H := catZero h m
  have he := T.dist_opposite_segments_sq H (opposite_mid_logs h x y) hpar ht
  rw [← CATZero.map_segment_of_dist h H (log h m) (dist_log_le h m) o x hx ht,
    ← CATZero.map_segment_of_dist h H (log h m) (dist_log_le h m) o y hy ht,
    log_dist_mid_endpoints] at he
  have hlo := dist_log_le h m (CATZero.segment h o x t) (CATZero.segment h o y t)
  have hhi := CATZero.radial_contraction h o x y ht
  have hlo' := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hlo
  rw [he] at hlo'
  nlinarith [mul_nonneg ht.1 (dist_nonneg (x := x) (y := y)),
    dist_nonneg (x := CATZero.segment h o x t) (y := CATZero.segment h o y t)]

/-- The tangent log preserves the base side of a triangle with midpoint CN
equality. This is the exact flat-triangle transfer needed by the obstruction. -/
theorem log_dist_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    dist (log h o x) (log h o y) = dist x y := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h o x y 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h o x y (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, radial_distance_of_midpoint_equality h o x y heq ⟨ht0.le, ht1⟩]
  field_simp

theorem log_mid_of_midpoint_equality (o x y : X)
    (heq : dist o (CATZero.mid h x y) ^ 2 =
      (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4) :
    log h o (CATZero.mid h x y) = CATZero.mid (catZero h o) (log h o x) (log h o y) :=
  CATZero.map_segment_of_dist h (catZero h o) (log h o) (dist_log_le h o) x y
    (log_dist_of_midpoint_equality h o x y heq) (by norm_num)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem segment_reverse (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : segment h y x (1 - t) = segment h x y t := by
  have hs := segment_between h x y (s := 1) (u := 0) (t := 1 - t)
    (by norm_num) (by norm_num) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [(segment_spec h x y).1, (segment_spec h x y).2.1,
    sub_sub_cancel, mul_one, mul_zero, add_zero] using hs

theorem mid_swap (h : CATZero X) (x y : X) : mid h y x = mid h x y := by
  have he := segment_reverse h x y (t := 1 / 2) (by norm_num)
  norm_num at he
  exact he

/-- A CN equality at any nontrivial interior point implies equality at the
midpoint. The proof uses only convexity on the appropriate half-segment. -/
theorem midpoint_equality_of_interior (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (heq : dist o (segment h x y t) ^ 2 = (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 -
      t * (1 - t) * dist x y ^ 2) :
    dist o (mid h x y) ^ 2 = (dist o x ^ 2 + dist o y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hhalf (a b : X) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
      (he : dist o (segment h a b s) ^ 2 = (1 - s) * dist o a ^ 2 + s * dist o b ^ 2 -
        s * (1 - s) * dist a b ^ 2) :
      dist o (mid h a b) ^ 2 = (dist o a ^ 2 + dist o b ^ 2) / 2 - dist a b ^ 2 / 4 := by
    have hc := segment_cn h a (mid h a b) o (t := 2 * s) ⟨by positivity, by linarith⟩
    have hsm : segment h a (mid h a b) (2 * s) = segment h a b s := by
      unfold mid
      rw [segment_mul h a b ⟨by positivity, by linarith⟩ (by norm_num)]
      congr 1
      ring
    rw [hsm, he, dist_left_mid] at hc
    apply le_antisymm (mid_cn h a b o)
    apply (mul_le_mul_iff_of_pos_left hs0).mp
    nlinarith
  by_cases htt : t ≤ 1 / 2
  · exact hhalf x y t ht.1 htt heq
  · have he : dist o (segment h y x (1 - t)) ^ 2 =
        (1 - (1 - t)) * dist o y ^ 2 + (1 - t) * dist o x ^ 2 -
          (1 - t) * (1 - (1 - t)) * dist y x ^ 2 := by
      rw [segment_reverse h x y ⟨ht.1.le, ht.2.le⟩, heq, dist_comm y x]
      ring
    have hh := hhalf y x (1 - t) (by linarith [ht.2]) (by linarith) he
    rw [mid_swap, dist_comm y x] at hh
    linarith

end CATZero

namespace TangentCone
variable {X : Type*} [MetricSpace X] (h : CATZero X)

theorem log_dist_of_interior_equality (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (heq : dist o (CATZero.segment h x y t) ^ 2 =
      (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    dist (log h o x) (log h o y) = dist x y :=
  log_dist_of_midpoint_equality h o x y (CATZero.midpoint_equality_of_interior h o x y ht heq)

end TangentCone
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

theorem dist_scale {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    dist (T.scale r x) (T.scale r y) = r * dist x y := by
  have he := T.radial_metric r r hr hr x y
  nlinarith [dist_nonneg (x := T.scale r x) (y := T.scale r y),
    mul_nonneg hr (dist_nonneg (x := x) (y := y))]

theorem scale_segment (h : CATZero X) {r : ℝ} (hr : 0 ≤ r) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.scale r (CATZero.segment h x y t) =
      CATZero.segment h (T.scale r x) (T.scale r y) t := by
  apply CATZero.eq_segment_of_dist h ht
  · rw [T.dist_scale hr, T.dist_scale hr, CATZero.segment_left h x y ht]
    ring
  · rw [T.dist_scale hr, T.dist_scale hr, CATZero.segment_right h x y ht]
    ring

theorem scale_add (h : CATZero X) {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.scale r (T.add h x y) = T.add h (T.scale r x) (T.scale r y) := by
  unfold add
  rw [T.scale_mul hr (by norm_num), mul_comm r 2,
    ← T.scale_mul (by norm_num) hr, CATZero.mid,
    T.scale_segment h hr x y (by norm_num)]
  rfl

end ConeData

namespace TangentCone
open Filter Topology UniformSpace
variable {X : Type*} [MetricSpace X] (h : CATZero X)

theorem log_radial (o x : X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    log h o (CATZero.segment h o x t) = (coneData h o).scale t (log h o x) := by
  change log h o (CATZero.segment h o x t) = scaleN h o t.toNNReal (log h o x)
  rw [log, log, scaleN_coe]
  apply dist_eq_zero.mp
  rw [Completion.dist_eq, TangentRay.dist_def]
  dsimp only [TangentRay.log, TangentRay.scale, NNReal.coe_one, NNReal.coe_mul, mul_one]
  rw [Real.coe_toNNReal _ ht.1, mul_one,
    CATZero.tangentDist_radial_left h o x x ht (by norm_num) ht.1,
    one_mul, CATZero.tangentDist_same]
  simp

/-- Equality of distances at all sufficiently small radial fractions transfers
exactly to the completed tangent cone. -/
theorem log_dist_of_radial_equal (o x y : X)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      dist (CATZero.segment h o x t) (CATZero.segment h o y t) = t * dist x y) :
    dist (log h o x) (log h o y) = dist x y := by
  rw [log, log, Completion.dist_eq, TangentRay.dist_def]
  change CATZero.tangentDist h o x y 1 1 = _
  apply tendsto_nhds_unique (CATZero.tangentDist_tendsto h o x y (by norm_num) (by norm_num))
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from eventually_mem_nhdsWithin,
    ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
  rw [mul_one, heq t ⟨ht0, ht1⟩]
  field_simp

/-- The fixed-fraction angle test of the source suffices; no exchange of
ultralimits and angles is used. -/
theorem log_dist_of_right_fractional (o x y : X)
    (hsq : dist x y ^ 2 = dist o x ^ 2 + dist o y ^ 2)
    (hlower : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      t ^ 2 * (dist o x ^ 2 + dist o y ^ 2) ≤
        dist (CATZero.segment h o x t) (CATZero.segment h o y t) ^ 2) :
    dist (log h o x) (log h o y) = dist x y := by
  apply log_dist_of_radial_equal h o x y
  intro t ht
  have hc := CATZero.radial_contraction h o x y ⟨ht.1.le, ht.2⟩
  have hl := hlower t ht
  rw [← hsq] at hl
  nlinarith [mul_nonneg ht.1.le (dist_nonneg (x := x) (y := y)),
    dist_nonneg (x := CATZero.segment h o x t) (y := CATZero.segment h o y t)]

end TangentCone
end HyperbolicObstruction

noncomputable section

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


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFanCounts
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink
attribute [local instance] Classical.propDecidable
namespace Mark
@[simp] lemma plain_map {F G : Type*} (e : F ≃ G) (m : Mark F) :
    (map e m).plain = m.plain := by cases m <;> rfl
end Mark
namespace IndexedFanData
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

def state (z : I) := Mark.plain ∘ D.mark z
def triangles : ℕ := ∑ z, Q (D.state z)
def turns : ℕ := ∑ z, T (D.state z)
def payments : ℕ := ∑ z, P (D.next z) (D.state z) (D.line z)
def boundary : ℕ := ∑ z, B (D.next z) (D.state z)
def isPartial (z : I) : Prop := ∃ i, D.mark z i = .absent
def partialCount : ℕ := ∑ z, if D.isPartial z then 1 else 0
def multiplicity (a : O) : ℕ := Fintype.card {f : F // D.occurrence f = a}
def maxMultiplicity : ℕ := Finset.univ.sup D.multiplicity
def weight : ℕ := max (Fintype.card I) D.maxMultiplicity

lemma sum_transport (g : (z : I) → L z → ℕ) :
    (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
      g ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i)) = ∑ z, ∑ i, g z i := by
  calc
    _ = ∑ z : Fin (Fintype.card I), ∑ i, g ((Fintype.equivFin I).symm z) i :=
      Finset.sum_congr rfl (fun z _ => Equiv.sum_comp (D.linkEquiv z).symm _)
    _ = _ := Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => ∑ i : L z, g z i)

lemma state_toFin (z : Fin (Fintype.card I)) (i : Fin (D.numberLink z)) :
    D.toFin.state z i = D.state ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i) := by
  simp [FanData.state,toFin,markFin,state]

lemma triangles_toFin : D.toFin.triangles = D.triangles := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.f) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).f)
lemma turns_toFin : D.toFin.turns = D.turns := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn) = _
  simp only [markFin,Mark.plain_map]
  exact D.sum_transport (fun z i => (D.state z i).turn)
lemma payments_toFin : D.toFin.payments = D.payments := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z), (D.markFin z i).plain.turn *
    (State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm i))) +
     State.bit (!(D.line ((Fintype.equivFin I).symm z) ((D.linkEquiv z).symm (D.nextFin z i)))))) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => (D.state z i).turn *
    (State.bit (!(D.line z i)) + State.bit (!(D.line z (D.next z i)))))
lemma boundary_toFin : D.toFin.boundary = D.boundary := by
  change (∑ z : Fin (Fintype.card I), ∑ i : Fin (D.numberLink z),
    State.boundary (D.markFin z i).plain (D.markFin z (D.nextFin z i)).plain) = _
  simp only [markFin,Mark.plain_map,D.nextFin_symm]
  exact D.sum_transport (fun z i => State.boundary (D.state z i) (D.state z (D.next z i)))

lemma partial_toFin (z : Fin (Fintype.card I)) :
    D.toFin.isPartial z ↔ D.isPartial ((Fintype.equivFin I).symm z) := by
  simp only [FanData.isPartial,toFin,markFin,Mark.map_absent,isPartial]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨(D.linkEquiv z).symm i,hi⟩
  · rintro ⟨i,hi⟩; exact ⟨D.linkEquiv z i,by simpa only [Equiv.symm_apply_apply] using hi⟩
lemma partialCount_toFin : D.toFin.partialCount = D.partialCount := by
  simp only [FanData.partialCount,D.partial_toFin,partialCount]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun z : I => if D.isPartial z then (1 : ℕ) else 0)
lemma multiplicity_toFin (a : Fin (Fintype.card O)) :
    D.toFin.multiplicity a = D.multiplicity ((Fintype.equivFin O).symm a) := by
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Fintype.equivFin F).symm
  intro f
  change Fintype.equivFin O (D.occurrence ((Fintype.equivFin F).symm f)) = a ↔ _
  exact (Equiv.eq_symm_apply _).symm
lemma maxMultiplicity_toFin : D.toFin.maxMultiplicity = D.maxMultiplicity := by
  change Finset.univ.sup (fun a => D.toFin.multiplicity a) = Finset.univ.sup D.multiplicity
  simp_rw [D.multiplicity_toFin]
  apply le_antisymm
  · apply Finset.sup_le
    intro a _
    exact Finset.le_sup (f := D.multiplicity) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro a _
    have hh := Finset.le_sup (s := Finset.univ) (f := fun a => D.multiplicity ((Fintype.equivFin O).symm a))
      (Finset.mem_univ (Fintype.equivFin O a))
    simpa only [Equiv.symm_apply_apply] using hh
lemma weight_toFin : D.toFin.weight = D.weight := by
  simp only [FanData.weight,weight,D.maxMultiplicity_toFin]

/-- Coordinate-free apex estimate. -/
theorem apex_bound :
    (D.turns : ℝ) + 2 * ((D.weight : ℝ) - Fintype.card F) ≤
      ((D.triangles : ℝ) + D.payments) / 2 + 2 * D.partialCount := by
  simpa only [D.turns_toFin,D.weight_toFin,D.triangles_toFin,D.payments_toFin,D.partialCount_toFin]
    using D.toFin.apex_bound
lemma triangles_le : D.triangles ≤ 5 * D.weight := by
  simpa only [D.triangles_toFin,D.weight_toFin] using D.toFin.triangles_le
lemma partial_le_boundary : 2 * D.partialCount ≤ D.boundary := by
  simpa only [D.partialCount_toFin,D.boundary_toFin] using D.toFin.partial_le_boundary

end IndexedFanData
end HyperbolicObstruction.FanLink
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedFanCards
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

abbrev TurnIndex := {p : Σ z,L z // ∃ f, D.mark p.1 p.2 = Mark.top f}
abbrev TriangleIndex := {p : Σ z,L z // D.mark p.1 p.2 = Mark.triangle}

lemma turnIndex_card : Fintype.card D.TurnIndex = D.turns := by
  rw [show Fintype.card D.TurnIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => ∃ f, D.mark p.1 p.2 = Mark.top f) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.turn]

lemma triangleIndex_card : Fintype.card D.TriangleIndex = D.triangles := by
  rw [show Fintype.card D.TriangleIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => D.mark p.1 p.2 = Mark.triangle) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  cases he : D.mark z i <;> simp [he,state,Mark.plain,State.f]

abbrev BoundaryIndex := {p : Σ z,L z // (D.state p.1 p.2).active ≠
  (D.state p.1 (D.next p.1 p.2)).active}

lemma boundaryIndex_card : Fintype.card D.BoundaryIndex = D.boundary := by
  rw [show Fintype.card D.BoundaryIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ)
    (fun p : Σ z,L z => (D.state p.1 p.2).active ≠ (D.state p.1 (D.next p.1 p.2)).active) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (D.state z i).active = (D.state z (D.next z i)).active <;>
    simp [State.boundary,h]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_turnIndex_card : Fintype.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).turnIndex_card)
lemma family_natTurnIndex_card : Nat.card (Σ j, (D j).TurnIndex) = ∑ j, (D j).turns := by
  rw [Nat.card_eq_fintype_card]
  exact family_turnIndex_card D
lemma family_natBoundaryIndex_card : Nat.card (Σ j, (D j).BoundaryIndex) = ∑ j, (D j).boundary := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).boundaryIndex_card)
lemma family_natTriangleIndex_card : Nat.card (Σ j, (D j).TriangleIndex) = ∑ j, (D j).triangles := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).triangleIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.IndexedPayment
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

/-- Outgoing and incoming exceptional-port incidences of selected top turns. -/
abbrev PaymentIndex := {p : (Σ z,L z) × Bool //
  (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
    D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false}

lemma paymentIndex_card : Fintype.card D.PaymentIndex = D.payments := by
  rw [show Fintype.card D.PaymentIndex = _ from Fintype.card_subtype _]
  have hh := Finset.sum_boole (R := ℕ) (fun p : (Σ z,L z) × Bool =>
    (∃ f, D.mark p.1.1 p.1.2 = Mark.top f) ∧
      D.line p.1.1 (if p.2 then p.1.2 else D.next p.1.1 p.1.2) = false) Finset.univ
  simp only [Nat.cast_id] at hh
  rw [← hh,Fintype.sum_prod_type,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases he : D.mark z i <;> cases hx : D.line z i <;> cases hy : D.line z (D.next z i) <;>
    simp [he, hx, hy, state, Mark.plain, State.turn,State.bit]

section Family
variable {J : Type*} [Fintype J] {I F : J → Type*} {O : Type*}
  {L : (j : J) → I j → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (F j)]
  [Fintype O] [∀ j z, Fintype (L j z)]
  (D : (j : J) → IndexedFanData (I j) (F j) O (L j))
lemma family_natPaymentIndex_card : Nat.card (Σ j, (D j).PaymentIndex) = ∑ j, (D j).payments := by
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun j _ => (D j).paymentIndex_card)
end Family
end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.FanActivation
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
namespace HyperbolicObstruction.FanLink.IndexedFanData
attribute [local instance] Classical.propDecidable
variable {I F O : Type*} {L : I → Type*} [Fintype I] [Fintype F] [Fintype O]
  [∀ z, Fintype (L z)] (D : IndexedFanData I F O L)

lemma multiplicity_le_card (a : O) : D.multiplicity a ≤ Fintype.card F := by
  exact Fintype.card_subtype_le _
lemma maxMultiplicity_le_card : D.maxMultiplicity ≤ Fintype.card F := by
  apply Finset.sup_le
  intro a _
  exact D.multiplicity_le_card a

/-- A positive-weight nominal fan is supported either by a selected top slot
or by a selected fan triangle. This includes slots omitted by a top boundary. -/
lemma activation_bound (h : 0 < D.weight) : 1 ≤ Fintype.card F + D.triangles := by
  by_cases hf : 0 < Fintype.card F
  · omega
  have hf0 : Fintype.card F = 0 := by omega
  have hm := D.maxMultiplicity_le_card
  have hi : 0 < Fintype.card I := by
    unfold weight at h
    omega
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp hi
  obtain ⟨x,hx⟩ := D.represented z
  have hx' : D.mark z x = .triangle := by
    cases he : D.mark z x with
    | absent => exact False.elim (hx he)
    | triangle => rfl
    | top f => exact False.elim ((Fintype.card_eq_zero_iff.mp hf0).false f)
  have ht : 0 < Fintype.card D.TriangleIndex := Fintype.card_pos_iff.mpr ⟨⟨⟨z,x⟩,hx'⟩⟩
  rw [D.triangleIndex_card] at ht
  omega

end HyperbolicObstruction.FanLink.IndexedFanData
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureRestrict
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

omit [DecidableEq D] in
lemma invariant_of_sameCycle {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) {a b : D} (hab : p.SameCycle a b) : P a ↔ P b := by
  have hh : SameCycle.setoid p ≤ Setoid.ker P :=
    sameCycle_le_of_apply (fun x => propext (hp x).symm)
  exact Iff.of_eq (hh hab)

lemma cycles_subtype_split {P : D → Prop} (p : Perm D)
    (hp : ∀ x, P (p x) ↔ P x) :
    cycles p = cycles (p.subtypePerm hp) +
      cycles (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x))) := by
  have hc := card_quotient_split (SameCycle.setoid p) P (invariant_of_sameCycle p hp)
  have he (Q : D → Prop) (hQ : ∀ x, Q (p x) ↔ Q x) :
      Nat.card (Quotient ((SameCycle.setoid p).comap (Subtype.val : Subtype Q → D))) =
        Nat.card (Quotient (SameCycle.setoid (p.subtypePerm hQ))) := by
    exact Nat.card_congr (Quotient.congrRight (fun a b => (sameCycle_subtypePerm_iff p hQ a b).symm))
  rw [he P hp,he (fun x => ¬ P x) (fun x => not_congr (hp x))] at hc
  simp only [cycles_eq_card_classes]
  exact_mod_cast hc


end HyperbolicObstruction.PictureSwitch
end
end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureEuler
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] [Fintype D]

namespace PictureMap
variable (M : PictureMap D)

/-- Connected components of the actual polygon identifications on darts. -/
def components : Setoid D := SameCycle.setoid M.vertex ⊔ SameCycle.setoid M.edge

omit [DecidableEq D] [Fintype D] in
lemma vertex_le_components : SameCycle.setoid M.vertex ≤ M.components := le_sup_left
omit [DecidableEq D] [Fintype D] in
lemma edge_le_components : SameCycle.setoid M.edge ≤ M.components := le_sup_right

omit [DecidableEq D] in
lemma face_le_components : SameCycle.setoid M.face ≤ M.components := by
  have h := sameCycle_mul_le M.vertex_le_components M.edge_le_components
  have he : M.vertex * M.edge = M.face := by
    rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rwa [he] at h

omit [DecidableEq D] in
lemma components_le {s : Setoid D}
    (hf : ∀ x, s x (M.face x)) (he : ∀ x, s x (M.edge x)) : M.components ≤ s := by
  apply sup_le
  · exact sameCycle_mul_le (sameCycle_le_of_apply hf) (sameCycle_le_of_apply he)
  · exact sameCycle_le_of_apply he

/-- Euler's upper bound for every finite oriented side-pairing, without
assuming a drawing or the surface classification theorem. -/
theorem euler_le : M.euler ≤ 2 * (Nat.card (Quotient M.components) : ℤ) := by
  classical
  obtain ⟨l,hl,hcard,hpairs⟩ := involution_pairs M.edge M.edge_sq
  have hsupp : M.edge.support = Finset.univ := by
    ext x
    simp [mem_support,M.edge_ne]
  rw [hsupp,Finset.card_univ] at hcard
  have hprod : swaps l = M.edge := hl
  have hc : joins (SameCycle.setoid M.vertex) l = M.components := by
    apply le_antisymm
    · apply joins_le _ _ _ M.vertex_le_components
      intro ab hab
      apply M.edge_le_components
      rw [← (hpairs ab hab).2]
      exact SameCycle.rfl.apply_right
    · apply sup_le
      · exact le_joins _ _
      · have h1 : SameCycle.setoid (1 : Perm D) ≤ SameCycle.setoid M.vertex := by
          intro a b hab
          exact (hab.eq_of_left rfl).sameCycle M.vertex
        have h := sameCycle_joins h1 l
        simpa only [one_mul,hprod] using h
  have h := potential_list (p := M.vertex) (s := SameCycle.setoid M.vertex) le_rfl l
  rw [hc,hprod] at h
  have he : M.vertex * M.edge = M.face := by rw [vertex,mul_assoc,M.edge_sq,mul_one]
  rw [he,← cycles_eq_card_classes M.vertex] at h
  have hn : (Fintype.card D : ℤ) = 2 * (l.length : ℤ) := by exact_mod_cast hcard.symm
  have heuler : M.euler = cycles M.vertex + cycles M.face - l.length := by
    rw [euler,hn]
    omega
  rw [heuler]
  omega

/-- Combinatorial genus zero, expressed directly on the actual side-pairing.
This definition neither asserts nor replaces a topological realization. -/
def GenusZero : Prop := M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
