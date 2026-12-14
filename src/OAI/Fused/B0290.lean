-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0285x1
import OAI.Fused.B0274
import OAI.Fused.B0264
import OAI.Fused.B0177
import OAI.Fused.B0235x1
import OAI.Fused.B0083
import Mathlib.Algebra.BigOperators.Fin
import OAI.Fused.B0153x2
import OAI.Fused.B0136
import OAI.Fused.B0256
import OAI.Fused.B0209x4
import OAI.Fused.B0225x0
import OAI.Fused.B0275

-- SOURCE OAI.Computability.BorderVNP.PackedWordCircuit
section
/-! # Shared Boolean circuits for public width calculations

Widths and interval offsets in §§6–7 are binary words. This compiler supplies the local
arithmetic of the sparse descriptor pass. Each occurrence of an operation contributes a
quadratic number of Boolean gates in the word length and reads its inputs by gate references.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Width operations used to delimit the selected prefix and retain both unused pieces. -/
inductive Op where
  | add | sub | minimum | maximum
  deriving DecidableEq

/-- Numerical semantics; subtraction saturates at zero. -/
def Op.apply : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .minimum => min
  | .maximum => max

private def formula (w : ℕ) (op : Op) (j : Fin w) : Expr (Fin w ⊕ Fin w) :=
  let a := fun i => StatementCircuit.Expr.input (.inl i)
  let b := fun i => StatementCircuit.Expr.input (.inr i)
  match op with
  | .add => addWord a b j
  | .sub => mux (leExpr Sum.inr Sum.inl) (subWord a b j) (.const false)
  | .minimum => mux (leExpr Sum.inl Sum.inr) (a j) (b j)
  | .maximum => mux (leExpr Sum.inl Sum.inr) (b j) (a j)

private theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

private theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

private theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

/-- A straight-line formula on binary descriptor fields. -/
inductive WidthExpr (I : Type*) where
  | field (i : I)
  | const (n : ℕ)
  | binary (op : Op) (a b : WidthExpr I)

namespace WidthExpr

variable {I : Type*}

/-- Unbounded natural-number value of a descriptor expression. -/
def eval (x : I → ℕ) : WidthExpr I → ℕ
  | .field i => x i
  | .const n => n
  | .binary op a b => op.apply (a.eval x) (b.eval x)

/-- Every intermediate result fits the installed binary word width. -/
def Fits (w : ℕ) (x : I → ℕ) : WidthExpr I → Prop
  | .field i => x i < 2^w
  | .const n => n < 2^w
  | .binary op a b => a.Fits w x ∧ b.Fits w x ∧ op.apply (a.eval x) (b.eval x) < 2^w

/-- Number of nodes of the descriptor expression. -/
def nodes : WidthExpr I → ℕ
  | .field _ | .const _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

variable [Fintype I]

/-- Actual AND/OR/NOT gate fragment exposing the word at its output pins. -/
noncomputable def frame (w : ℕ) : WidthExpr I → Frame (I × Fin w) (Fin w)
  | .field i => Frame.initial (fun j => (i,j))
  | .const n => (Frame.initial (id : I × Fin w → _)).step (fun j =>
      .const ((ParseBatchCounts.numberWords w).symm ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
  | .binary op a b => (Crossing.parallelFrame (frame w a) (frame w b)).step (formula w op)

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCutCircuit
section
/-! # Boolean execution of the public interval split

Each sorted cable row and each constant-numbered pool determines a cut descriptor. The Boolean
circuit here produces the actual old bit offset, selected width and new terminal offset of the
network in `ShortenSeedDescriptor`. All rows share the previous sorting and prefix-scan gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CutCircuit

open VPVNP.VerifierNetwork Word ParseBatchSort Shortening.SeedIntervals

/-- Four word operands after the sorting and bin-prefix scans. -/
inductive Input where | start | width | lo | hi
  deriving DecidableEq

instance : Fintype Input :=
  ⟨{.start, .width, .lo, .hi}, by intro i; cases i <;> simp⟩

/-- Three quantities needed at each endpoint when writing the sparse terminal plan. -/
inductive Result where | start | span | ordinal
  deriving DecidableEq

instance : Fintype Result :=
  ⟨{.start, .span, .ordinal}, by intro i; cases i <;> simp⟩

/-- Public input words of the actual split-network descriptor. -/
def Input.read (d : CutDescriptor) : Input → ℕ
  | .start => d.start | .width => d.width | .lo => d.lo | .hi => d.hi

/-- The actual start, width and terminal ordinal used by the chosen band. -/
def Result.read (d : CutDescriptor) : Result → ℕ
  | .start => d.localStart | .span => d.span | .ordinal => d.ordinal

private def offset (side : Input) : WidthExpr Input :=
  .binary .minimum (.field .width) (.binary .sub (.field side) (.field .start))

private def expression : Result → WidthExpr Input
  | .start => offset .lo
  | .span => .binary .sub (offset .hi) (offset .lo)
  | .ordinal => .binary .sub (.binary .add (.field .start) (offset .lo)) (.field .lo)

private theorem exact_eval (d : CutDescriptor) (r : Result) :
    (expression r).eval (Input.read d) = r.read d := by cases r <;> rfl

private theorem safe {d : CutDescriptor} {w : ℕ} (hroom : d.start + d.width < 2^w)
    (hlo : d.lo < 2^w) (hhi : d.hi < 2^w) (r : Result) :
    (expression r).Fits w (Input.read d) := by
  cases r <;> simp only [expression, offset, WidthExpr.Fits, WidthExpr.eval, Op.apply, Input.read] <;> omega

private theorem nodes (r : Result) : (expression r).nodes ≤ 11 := by cases r <;> decide

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_local_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (i : Row) (d : CutDescriptor),
        (∀ f, value (fun j => source.eval x (i,f,j)) = f.read d) →
        d.start + d.width < 2^w → d.lo < 2^w → d.hi < 2^w →
        ∀ r, value (fun j => out.eval x (i,r,j)) = r.read d := by
  classical
  let leaf (i : Row × Result) : Frame (Row × Input × Fin w) (Fin w) :=
    ((expression i.2).frame w).subst (Frame.initial (fun f => (i.1,f)))
  obtain ⟨joint, hj, he⟩ := Crossing.exists_parallelFrames leaf
  let names (z : Row × Result × Fin w) : Σ _ : Row × Result, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select names).subst source, ?_, ?_⟩
  · have hl (i : Row × Result) : (leaf i).size ≤ 1100 * (w+1)^2 := by
      simp only [leaf, Frame.subst_size, Frame.initial_size, zero_add]
      exact ((expression i.2).frame_size w).trans (by
        have hn := Nat.mul_le_mul_right (100 * (w+1)^2) (nodes i.2)
        simpa only [← Nat.mul_assoc] using hn)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have hcard : Fintype.card Result = 3 := by decide
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcard, nsmul_eq_mul] at hsum
    rw [Frame.subst_size, Frame.select_size]
    calc
      _ ≤ source.size + (1 + (Fintype.card Row * 3) * (1100 * (w+1)^2)) :=
        Nat.add_le_add_left (hj.trans (Nat.add_le_add_left hsum 1)) _
      _ = _ := by ring
  · intro x i d hinput hroom hlo hhi r
    let z := fun p : Input × Fin w => source.eval x (i,p)
    have hzin : (fun f => value (fun j => z (f,j))) = Input.read d := funext hinput
    have hfit : (expression r).Fits w (fun f => value (fun j => z (f,j))) := by
      rw [hzin]
      exact safe hroom hlo hhi r
    calc
      _ = value (fun j => ((expression r).frame w).eval z j) := by
        apply congrArg value
        funext j
        simp only [Frame.subst_eval, Frame.select_eval, names, he, leaf]
        congr 1
        funext p
        simp [z]
      _ = (expression r).eval (fun f => value (fun j => z (f,j))) :=
        (expression r).frame_value w z hfit
      _ = r.read d := by rw [hzin, exact_eval]

/-- Actual batched descriptor circuit. Sorting and group prefix computation can be spliced
once as `source`, independently of the number of bands read. -/
theorem exists_cutFrame {σ Row : Type*} [Fintype σ] [Fintype Row] (w : ℕ)
    (source : Frame σ (Row × Input × Fin w)) :
    ∃ out : Frame σ (Row × Result × Fin w),
      out.size ≤ source.size + 1 + Fintype.card Row * (3300 * (w+1)^2) ∧
      ∀ (x : σ → Bool) (d : Row → CutDescriptor),
        (∀ i f, value (fun j => source.eval x (i,f,j)) = f.read (d i)) →
        (∀ i, (d i).start + (d i).width < 2^w ∧ (d i).lo < 2^w ∧ (d i).hi < 2^w) →
        ∀ i r, value (fun j => out.eval x (i,r,j)) = r.read (d i) := by
  obtain ⟨f,hf,he⟩ := exists_local_cutFrame w source
  exact ⟨f,hf,fun x d h fit i => he x i (d i) (h i) (fit i).1 (fit i).2.1 (fit i).2.2⟩

end Packing.CutCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacket
section
/-! # Public word programs for sparse record packets

The static shape includes the tags, list lengths, and fixed port strides.
Variable fields are binary word expressions. Compiling the shape produces
the actual flat word sequence read by the packet parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

/-- Three computed operands of a sparse port. -/
structure PortCode (I : Type*) where
  /-- First bit of the port in the cell-local bank. -/
  base : WidthExpr I
  /-- Increment between the starts of consecutive copies. -/
  copyStride : WidthExpr I
  /-- Increment between adjacent lanes of a copy. -/
  laneStride : WidthExpr I

/-- The packet's two scalar operands and two ports of a compact feeder route. -/
structure RouteCode (I : Type*) where
  /-- Histogram letter served by this route. -/
  term : WidthExpr I
  /-- Number of one-copy lanes on this feeder. -/
  lanes : WidthExpr I
  /-- Port of the gathered exterior bundle. -/
  original : PortCode I
  /-- Port indexed by occurrence in the chosen subsequence. -/
  compact : PortCode I

/-- The four sparse record shapes with public arithmetic operands. -/
inductive RecordCode (I : Type*) where
  | zero (copies width : WidthExpr I) (p : PortCode I)
  | equal (copies width : WidthExpr I) (src dst : PortCode I)
  | box (id base copies stride : WidthExpr I)
  | profile (copies : WidthExpr I) (selector : PortCode I) (width : WidthExpr I)
      (hist : List (WidthExpr I)) (routes : List (RouteCode I))

variable {I : Type*} (x : I → ℕ)

/-- Read three computed words as a port in the owning cell's bank. -/
def PortCode.read (p : PortCode I) : Port := ⟨p.base.eval x,p.copyStride.eval x,p.laneStride.eval x⟩

/-- Read the compact routing rule assembled from its public words. -/
def RouteCode.read (r : RouteCode I) : Route :=
  ⟨r.term.eval x,r.lanes.eval x,r.original.read x,r.compact.read x⟩

/-- Actual record produced by a static row shape at these operand values. -/
def RecordCode.read : RecordCode I → Record
  | .zero n w p => .zero (n.eval x) (w.eval x) (p.read x)
  | .equal n w s t => .equal (n.eval x) (w.eval x) (s.read x) (t.read x)
  | .box i b n d => .box (i.eval x) (b.eval x) (n.eval x) (d.eval x)
  | .profile n s w h rs => .profile (n.eval x) (s.read x) (w.eval x) (h.map (WidthExpr.eval x)) (rs.map (RouteCode.read x))

private def portWords (p : PortCode I) := [p.base,p.copyStride,p.laneStride]

private def routeWords (r : RouteCode I) := [r.term,r.lanes] ++ portWords r.original ++ portWords r.compact

/-- The exact tagged wire representation before evaluation of the public operands. -/
def RecordCode.words : RecordCode I → List (WidthExpr I)
  | .zero n w p => [.const 0,n,w] ++ portWords p
  | .equal n w s t => [.const 1,n,w] ++ portWords s ++ portWords t
  | .box i b n d => [.const 2,i,b,n,d]
  | .profile n s w h rs =>
      [.const 3,n] ++ portWords s ++ [w] ++ (.const h.length :: h) ++
        (.const rs.length :: rs.flatMap routeWords)

private theorem routeWords_eval (r : RouteCode I) :
    (routeWords r).map (WidthExpr.eval x) = Packet.route (r.read x) := rfl

/-- The arithmetic word list serializes exactly one real typed packet record. -/
theorem RecordCode.words_eval (r : RecordCode I) :
    r.words.map (WidthExpr.eval x) = Packet.record (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [words,read,Packet.record,Packet.vector,Packet.fieldList,List.map_append,
      List.map_cons,List.map_nil,WidthExpr.eval,List.length_map,List.map_flatMap,List.flatMap_map]
    congr 2

/-- The static, flattened expressions for a length-prefixed record list. -/
def tape (rows : List (RecordCode I)) : List (WidthExpr I) :=
  .const rows.length :: rows.flatMap RecordCode.words

/-- Executing the flat tape gives the exact record-count word and payload of the typed packet. -/
theorem tape_eval (rows : List (RecordCode I)) :
    (tape rows).map (WidthExpr.eval x) = Packet.fieldList Packet.record (rows.map (RecordCode.read x)) := by
  simp only [tape,Packet.fieldList,List.map_cons,List.length_map,List.map_flatMap,List.flatMap_map,
    WidthExpr.eval]
  congr 1
  apply List.flatMap_congr
  intro r _
  exact r.words_eval x

variable [Fintype I]

/-- A gate list emits every word of every typed site packet. The input frame,
which can compute addresses shared by many records, is charged only once. -/
theorem exists_tapeFrame {S σ : Type*} [Fintype S] [Fintype σ] (rows : S → List (RecordCode I)) (w : ℕ)
    (source : Frame σ (S × I × Fin w)) :
    let O := Σ s : S, Fin (tape (rows s)).length
    ∃ f : Frame σ (O × Fin w),
      f.size ≤ source.size + 1 + (∑ z : O, (tape (rows z.1))[z.2].nodes) * (100*(w+1)^2) ∧
      ∀ x (z : O),
        let fields := fun i => value (fun j => source.eval x (z.1,i,j))
        (tape (rows z.1))[z.2].Fits w fields →
        value (fun j => f.eval x (z,j)) = (Packet.fieldList Packet.record
          ((rows z.1).map (RecordCode.read fields)))[z.2.val]?.getD 0 := by
  classical
  intro O
  let leaf (z : O) := ((tape (rows z.1))[z.2].frame w).subst
    (Frame.initial (fun i : I × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : O × Fin w) : Σ _ : O, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (z : O) : (leaf z).size ≤ (tape (rows z.1))[z.2].nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (tape (rows z.1))[z.2].frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x z fields hfit
    let input := fun p : I × Fin w => source.eval x (z.1,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (z,j)) =
        ((tape (rows z.1))[z.2].frame w).eval input := by
      funext j
      simp [pins,he,leaf,input]
      congr 1
      funext k
      simp
    rw [hv,(tape (rows z.1))[z.2].frame_value w input hfit, ← tape_eval fields (rows z.1)]
    simp [fields,input]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedProfileCounts
section
/-! # Checking a public profile by its counts

The selector words themselves are private. The public protocol can check a profile using
only the fixed list of counts. Summing the counts certifies attainability of the exact
histogram used by the tensor identity, also for an empty match.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

private def letters {A j : ℕ} (p : Fin A → ℕ) (hj : ∑ a, p a = j) :
    ((a : Fin A) × Fin (p a)) ≃ Fin j := finSigmaFinEquiv.trans (finCongr hj)

/-- A count tuple occurs among the joint profiles exactly when its entries sum to the matched
block count. One witness word orders all occurrences by their letter. -/
theorem profile_iff_total {A j : ℕ} (p : Fin A → ℕ) : p ∈ profiles A j ↔ ∑ a, p a = j := by
  constructor
  · rintro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using (cableWidth u rfl (fun _ => 1)).symm
  · intro hj
    let e := letters p hj
    let word : Fin j → Fin A := fun i => (e.symm i).1
    refine Finset.mem_image.mpr ⟨word, Finset.mem_univ _, ?_⟩
    funext a
    change (Finset.univ.filter fun i => word i = a).card = p a
    rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_sigma]
    simp [word]

/-- The width of the running total includes enough carry bits even for malformed profiles. -/
theorem profile_sum_fits {A w : ℕ} (p : Fin A → ℕ) (hp : ∀ a, p a < 2^w) :
    ∑ a, p a < 2^(w + Nat.clog 2 (A+1)) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hp a).le)
  have hg := Nat.le_pow_clog (by decide : 1 < 2) (A+1)
  rw [pow_add]
  calc
    _ ≤ A * 2^w := by simpa using bound
    _ < (A+1) * 2^w := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (2^w) hg

private def totalExpr {A : ℕ} : List (Fin A) → WidthExpr (Option (Fin A))
  | [] => .const 0
  | a :: as => .binary .add (.field (some a)) (totalExpr as)

private theorem total_value {A : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A)) :
    (totalExpr xs).eval p = (xs.map (p ∘ some)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr, WidthExpr.eval, Op.apply, ih]

private theorem total_fits {A W : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A))
    (h : (xs.map (p ∘ some)).sum < 2^W) : (totalExpr xs).Fits W p := by
  induction xs with
  | nil => simp [totalExpr,WidthExpr.Fits]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at h
    exact ⟨by change p (some a) < 2^W; omega, ih (by omega), by simpa [total_value, WidthExpr.eval, Op.apply] using h⟩

private theorem total_nodes {A : ℕ} (xs : List (Fin A)) :
    (totalExpr xs).nodes = 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr,WidthExpr.nodes,ih]; omega

private def extend {α : Type*} {w : ℕ} (blank : α) (x : Fin w → α) :
    (h : ℕ) → Fin (w+h) → α
  | 0 => x
  | h+1 => Fin.cons blank (extend blank x h)

private theorem extend_value {w : ℕ} (x : Fin w → Bool) (h : ℕ) :
    value (extend false x h) = value x := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [extend, value] using ih

private theorem extend_map {α β : Type*} {w : ℕ} (f : α → β) (b : α) (x : Fin w → α) (h : ℕ) :
    f ∘ extend b x h = extend (f b) (f ∘ x) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    refine Fin.cases rfl (fun j => congrFun ih j) i

private def widen {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : Expr (Option (Fin A) × Fin w) :=
  extend (.const false) (fun j => .input (i.1,j)) h i.2

private theorem widen_size {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : (widen h i).size = 1 := by
  have he := extend_map BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size
    (.const false : Expr (Option (Fin A) × Fin w)) (fun j => .input (i.1,j)) h
  change _ = 1
  rw [show (widen h i).size = extend 1 (fun _ : Fin w => 1) h i.2 from congrFun he i.2]
  have all (k : ℕ) : ∀ j, extend 1 (fun _ : Fin w => (1 : ℕ)) k j = 1 := by
    intro j
    induction k with
    | zero => rfl
    | succ k ih => exact Fin.cases rfl ih j
  exact all _ _

/-- A public guard on the counts and matched size. Every count field and the matched size use
`w` bits; internal addition uses extra carry bits. The predicate is computed for every
setting of the public bits. -/
theorem exists_profileGuard (A w : ℕ) :
    let W := w + Nat.clog 2 (A+1)
    ∃ f : Frame (Option (Fin A) × Fin w) Unit,
      f.size ≤ (A+1)*W + (2*A+1)*(100*(W+1)^2) + (30*W+3) ∧
      ∀ x, f.eval x () = true ↔
        (fun a : Fin A => value (fun j => x (some a,j))) ∈ profiles A (value (fun j => x (none,j))) := by
  classical
  let h := Nat.clog 2 (A+1)
  let W := w + h
  let big := (Frame.initial (id : Option (Fin A) × Fin w → _)).step (widen h)
  let tot := (totalExpr (List.finRange A)).frame W
  let target : Frame (Option (Fin A) × Fin W) (Fin W) := Frame.initial fun j => (none,j)
  let pair := (Crossing.parallelFrame tot target).subst big
  let test : Expr (Fin W ⊕ Fin W) := .and (leExpr Sum.inl Sum.inr) (leExpr Sum.inr Sum.inl)
  refine ⟨pair.step (fun _ => test), ?_, ?_⟩
  · have hbig : big.size ≤ (A+1)*W := by
      simpa [big,W] using Frame.step_size_le (Frame.initial (id : Option (Fin A) × Fin w → _))
        (widen h) 1 (fun i => (widen_size h i).le)
    have htot : tot.size ≤ (2*A+1)*(100*(W+1)^2) := by
      simpa [tot,total_nodes] using (totalExpr (List.finRange A)).frame_size W
    have ht := Frame.step_size_le pair (fun _ : Unit => test) (30*W+3) (fun _ => by
      dsimp [test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size]
      rw [leExpr_size,leExpr_size]; omega)
    simp only [Fintype.card_unique, one_mul, pair, Frame.subst_size, Crossing.parallelFrame_size,
      target, Frame.initial_size, add_zero] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.add_le_add hbig htot) _)
  · intro x
    let p := fun i : Option (Fin A) => value (fun j => x (i,j))
    have hwide (i : Option (Fin A)) : value (fun j => big.eval x (i,j)) = p i := by
      trans value (extend false (fun j => x (i,j)) h)
      · apply congrArg value; funext j
        simp only [big,Frame.step_eval,widen]
        exact congrFun (extend_map (fun e : Expr _ => e.eval ((Frame.initial id).eval x))
          (.const false) (fun k : Fin w => .input (i,k)) h) j |>.trans (by
            apply congrArg (fun z => extend false z h j)
            funext k
            simp [BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval])
      · exact extend_value _ _
    have fit := profile_sum_fits (fun a => p (some a)) (fun _ => value_lt _)
    have sumlist : ((List.finRange A).map (p ∘ some)).sum = ∑ i, p (some i) := by
      rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; rfl
    have hd : (totalExpr (List.finRange A)).Fits W p := total_fits _ _ (sumlist ▸ fit)
    have hleft : value (pair.eval x ∘ Sum.inl) = ∑ a, p (some a) := by
      change value (fun j => pair.eval x (.inl j)) = _
      simp only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inl,tot]
      have hv : (fun i => value (fun j => big.eval x (i,j))) = p := funext hwide
      have hfit : (totalExpr (List.finRange A)).Fits W (fun i => value (fun j => big.eval x (i,j))) :=
        hv.symm ▸ hd
      rw [(totalExpr (List.finRange A)).frame_value W _ hfit, hv, total_value, sumlist]
    have hright : value (pair.eval x ∘ Sum.inr) = p none := by
      change value (fun j => pair.eval x (.inr j)) = _
      simpa only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inr, target, Frame.initial_eval]
        using hwide none
    rw [profile_iff_total]
    simp only [Frame.step_eval,test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      leExpr_eval,hleft,hright,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨h₁,h₂⟩ => le_antisymm h₁ h₂, fun e => ⟨e.le,e.ge⟩⟩

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfiles
section
/-! # Executing public profile choices at all seeds

An accepted fixed-width tuple indexes one and only one term of the physical tensor sum.
Conversely every term has one such tuple, also at a seed with no matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- Publicly guessed histogram bits, with one fixed-width word per term per seed. -/
abbrev HistogramBits (w : ℕ) := A → Fin e.count → Fin w → Bool

/-- Exactly the public bits accepted by the profile count check at every seed. -/
def Accepted (j : A → ℕ) {w : ℕ} (bits : HistogramBits e (A := A) w) : Prop :=
  ∀ a, (fun t => value (bits a t)) ∈ Crossing.Profile.profiles e.count (j a)

/-- With enough bits for the matched size, accepted transcripts are in bijection with
the actual term indices of the simultaneous profile tensor identity. -/
noncomputable def branches {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w) :
    {bits : HistogramBits e w // Accepted e j bits} ≃ ProfileCounts e j where
  toFun x a := ⟨fun t => value (x.val a t),x.property a⟩
  invFun q := by
    have h (a : A) (t : Fin e.count) : (q a).val t < 2^w :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((q a).val i)) (Finset.mem_univ t)).trans_lt
        ((profileCounts_total e j q a).trans_lt (room a))
    let b (a : A) (t : Fin e.count) := (ParseBatchCounts.numberWords w).symm ⟨(q a).val t,h a t⟩
    refine ⟨b, fun a => ?_⟩
    have hb : (fun t => value (b a t)) = (q a).val := funext fun _ => ParseBatchCounts.value_encode _
    rw [hb]
    exact (q a).property
  left_inv x := by
    apply Subtype.ext
    funext a t
    apply value_injective w
    exact ParseBatchCounts.value_encode _
  right_inv q := by
    funext a
    apply Subtype.ext
    funext t
    exact ParseBatchCounts.value_encode _

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

/-- Number of gates sufficient for one count checker, including its carry bits. -/
def guardBudget (terms w : ℕ) : ℕ :=
  let W := w + Nat.clog 2 (terms+1)
  (terms+1)*W + (2*terms+1)*(100*(W+1)^2) + (30*W+3)

/-- The actual Boolean check returns one validity bit per seed. A source frame can
supply the matched sizes from the sorting/pool pass and the guessed count words jointly.
Every bit setting, including a malformed word tuple, has the displayed acceptance semantics. -/
theorem exists_checks [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ A, f.size ≤ source.size + 1 + Fintype.card A * guardBudget e.count w ∧
      ∀ x, (∀ a, f.eval x a = true) ↔ Accepted e
        (fun a => value (fun j => source.eval x (a,none,j)))
        (fun a t j => source.eval x (a,some t,j)) := by
  classical
  obtain ⟨g,hg,hvalue⟩ := exists_profileGuard e.count w
  let one (a : A) := g.subst (Frame.initial (fun i : Option (Fin e.count) × Fin w => (a,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames one
  let pick (a : A) : Σ _ : A, Unit := ⟨a,()⟩
  refine ⟨(joint.select pick).subst source, ?_, fun x => ?_⟩
  · have hlocal (a : A) : (one a).size ≤ guardBudget e.count w := by simpa [one,guardBudget] using hg
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · apply forall_congr'
    intro a
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have ha : ((joint.select pick).subst source).eval x a = g.eval z () := by
      simp [pick,he,one,z]
      congr 1
      funext i
      simp
    rw [ha]
    exact hvalue z

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPhysicalCodec
section
/-! # Fixed public words for the measured physical shortening steps

The guess pins at a stage are addressed by deck tile, relative bin, identity
term and bit position. Given the actual child states, the matched block
counts determine which settings of these pins are valid. Every valid setting
recovers the unique physical summand and the associated successor state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Physical

open Shortening Shortening.Adaptive Packing BankCircuit Crossing Cover VPVNP.VerifierNetwork
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Absolute addresses of the canonical seed bins at this physical round. -/
abbrev Seed (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ) (i : Fin b) :=
  (I → Deck (depth (i.val+1)+1)) × B i

/-- The computed number of complete crossing blocks at a seed after the actual
children are combined and their bins are measured. -/
noncomputable def matchedBlocks (i : Fin b) (c : Fin k → A i.val) : Seed I B depth i → ℕ :=
  SeedIntervals.blocks (parallelPacks fun j => (view i.val (c j)).pack).layout
    (F.step i c).bin (F.step i c).perm m

/-- The fixed public word widths fit the matched block count at each physical node. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, matchedBlocks F i c a < 2^w i.val

/-- Every count fits if the child network's combined cable widths fit. The paper
uses the descriptor and expanded-weight bounds to allocate this binary word. -/
theorem fits_of_widths {w : ℕ → ℕ} (hm : 0 < m) (hw : ∀ (i : Fin b) (c : Fin k → A i.val),
    let p := parallelPacks fun j => (view i.val (c j)).pack
    (∑ z, p.layout.width z) < 2^w i.val) : Fits F w := by
  intro i c a
  let p := parallelPacks fun j => (view i.val (c j)).pack
  have hd := CombiningStep.blocks_le_donor p (F.step i c).bin (F.step i c).perm hm a
  apply hd.trans_lt
  rw [SeedIntervals.count_eq_sum]
  apply lt_of_le_of_lt _ (hw i c)
  exact Finset.sum_le_sum fun z _ => by split <;> first | exact le_rfl | exact Nat.zero_le _

/-- Public relative bin labels, extended by an empty type beyond the prepared stages. -/
def RelativeAt {b : ℕ} (B : Fin b → Type) (j : ℕ) : Type :=
  if h : j < b then B ⟨j,h⟩ else Empty

instance relativeFintype {b : ℕ} (B : Fin b → Type) [∀ i, Fintype (B i)] (j : ℕ) :
    Fintype (RelativeAt B j) := by unfold RelativeAt; split <;> infer_instance

private def relativeEquiv (i : Fin b) : RelativeAt B i.val ≃ B i :=
  Equiv.cast (dite_eq_left i.isLt)

/-- All guess pins of one node, with the count of terms fixed by the paid identity. -/
abbrev Pin (I : Type) {b : ℕ} (B : Fin b → Type) (depth : ℕ → ℕ)
    (terms : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ((I → Deck (depth (j+1)+1)) × RelativeAt B j) × Fin terms × Fin (w j)

/-- Static bit address of one physical seed's term-count word. -/
def guessPin (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i) (t : Fin e.count)
    (l : Fin (w i.val)) : Pin I B depth e.count w i.val :=
  ((a.1,(relativeEquiv i).symm a.2),t,l)

/-- Physical stage pins and finite-round history pins differ only by the
extension of the relative-bin family outside the prepared depth. -/
def pinEquiv (w : ℕ → ℕ) (i : Fin b) :
    (Seed I B depth i × Fin e.count × Fin (w i.val)) ≃ Pin I B depth e.count w i.val :=
  ((Equiv.refl _).prodCongr (relativeEquiv i).symm).prodCongr (Equiv.refl _)

omit [NeZero D] [Fintype I] [∀ i, Fintype (B i)] in
/-- The history bit addressed by a physical triple is the bit at the actual guess pin. -/
theorem pinEquiv_apply (w : ℕ → ℕ) (i : Fin b) (a : Seed I B depth i)
    (t : Fin e.count) (l : Fin (w i.val)) :
    pinEquiv (e := e) w i (a,t,l) = guessPin (e := e) w i a t l := rfl

/-- Uncurrying the static public pins recovers the exact histogram words
checked by the bank circuit. -/
def fields (w : ℕ → ℕ) (i : Fin b) :
    (Pin I B depth e.count w i.val → Bool) ≃ HistogramBits e (A := Seed I B depth i) (w i.val) where
  toFun x a t l := x (guessPin (e := e) w i a t l)
  invFun x j := x (j.1.1,relativeEquiv i j.1.2) j.2.1 j.2.2
  left_inv x := by funext ⟨⟨a,s⟩,t,l⟩; simp [guessPin]
  right_inv x := by funext ⟨a,s⟩ t l; simp [guessPin]

/-- The exact bijection of the bank guard specializes to the actual dependent
choice type of the physical tree at this child tuple. -/
noncomputable def indices {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (matchedBlocks F i c) (hw i c)

/-- Encode the physical step's actual histogram choices on fixed, child-independent
pins. This codec can be used directly by the full adaptive tree. -/
noncomputable def codec {w : ℕ → ℕ} (hw : Fits F w) :
    Codec F.system (Pin I B depth e.count w) where
  word j hj c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm
    ((indices F hw ⟨j,hj⟩ c).symm q).val
  injective j hj c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,hj⟩).symm.injective.comp
    (Subtype.val_injective.comp (indices F hw ⟨j,hj⟩ c).symm.injective)

/-- The local encoder image is exactly the guard on the *computed* matched
sizes. Thus even invalid guesses and empty seeds have fixed semantics. -/
theorem word_image {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (x : Pin I B depth e.count w i.val → Bool) :
    (∃ q, (codec F hw).word i.val i.isLt c q = x) ↔
      Accepted e (matchedBlocks F i c) (fields (e := e) w i x) := by
  let f := fields (I := I) (B := B) (depth := depth) (e := e) w i
  let ix := indices F hw i c
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (matchedBlocks F i c) (f (f.symm (ix.symm q).val))
    exact (f.apply_symm_apply _).symm ▸ (ix.symm q).property
  · intro hx
    let u := (⟨f x,hx⟩ : {v // Accepted e (matchedBlocks F i c) v})
    refine ⟨ix u,?_⟩
    change f.symm (ix.symm (ix u)).val = x
    rw [ix.symm_apply_apply]
    exact f.symm_apply_apply x

/-- Feed the matched-size wires and the public guess wires to the physical bank guard.
At each child tuple, simultaneous success of its seed flags is precisely membership
in the local codec's image. The new gates include one real count checker per seed. -/
theorem exists_image_checks {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b)
    {σ : Type*} [Fintype σ] (source : Frame σ (Seed I B depth i × Option (Fin e.count) × Fin (w i.val))) :
    ∃ f : Frame σ (Seed I B depth i),
      f.size ≤ source.size + 1 + Fintype.card (Seed I B depth i) * guardBudget e.count (w i.val) ∧
      ∀ (x : σ → Bool) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool),
        (∀ a, ParseBatchSort.value (fun l => source.eval x (a,none,l)) = matchedBlocks F i c a) →
        (∀ a t l, source.eval x (a,some t,l) = fields (e := e) w i g a t l) →
        ((∀ a, f.eval x a = true) ↔ ∃ q, (codec F hw).word i.val i.isLt c q = g) := by
  obtain ⟨f,hs,he⟩ := exists_checks e (w i.val) source
  refine ⟨f,hs,?_⟩
  intro x c g hm hg
  rw [he x, word_image F hw]
  rw [funext hm, funext fun a => funext fun t => funext (hg a t)]

/-- Accepted local words reconstruct the genuine successor pack, including
its tensor, charged wire length, and midpoint concentration. -/
theorem decoded_state {w : ℕ → ℕ} (hw : Fits F w) (i : Fin b) (c : Fin k → A i.val)
    (u : {v : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (matchedBlocks F i c) v}) :
    let q := indices F hw i c u
    let state := view (i.val+1) ((F.system.choose i.val i.isLt c).term q)
    let pack := (F.step i c).result e q
    state.pack.tensor = pack.pack.tensor ∧ state.length = pack.length ∧
      state.concentration = pack.concentration := by
  let q := indices F hw i c u
  exact ⟨funext (F.tensor i c q),F.length i c q,F.concentration i c q⟩

end PackedHistoryCircuit.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCapacity
section
/-! # Restricting adaptive histories to their physical capacity invariant

Taking a subtype of the child states lets the encoder bound its words only
on admissible packs. For any fixed tuple of admissible leaves, the restricted
and original trees contain exactly the same profile choices, with identical
output states after forgetting the proofs of the capacity invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Capacity

open Shortening Shortening.Adaptive Packing

variable {k b : ℕ} {A : ℕ → Type*}

/-- The next physical state satisfies its bound for every term above bounded children. -/
def Closed (S : System k b A) (good : ∀ n, A n → Prop) : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j), (∀ i, good j (c i)) →
    ∀ u, good (j+1) ((S.choose j hj c).term u)

/-- Restrict only the states. Every local profile index, including multiplicities
of equal output states, is retained. -/
def restrict (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good) :
    System k b (fun n => {x // good n x}) where
  choose j hj c :=
    let old := S.choose j hj (fun i => (c i).val)
    ⟨old.Index,old.finite,fun u => ⟨old.term u,closed j hj _ (fun i => (c i).property) u⟩⟩

/-- Forget the capacity proofs on the original input leaves. -/
def eraseLeaves {X : Type*} {p : X → Prop} : (n : ℕ) → Leaves k {x // p x} n → Leaves k X n
  | 0, x => x.val
  | n+1, x => fun i => eraseLeaves n (x i)

/-- Admissible original leaves can be supplied directly to the restricted system. -/
def liftLeaves {X : Type*} {p : X → Prop} :
    (n : ℕ) → (x : Leaves k X n) → allLeaves p n x → Leaves k {x // p x} n
  | 0, x, h => ⟨x,h⟩
  | n+1, x, h => fun i => liftLeaves n (x i) (h i)

/-- Forgetting the capacity proofs recovers the supplied input tuple exactly. -/
theorem erase_lift {X : Type*} {p : X → Prop} (n : ℕ) (x : Leaves k X n) (h : allLeaves p n x) :
    eraseLeaves n (liftLeaves n x h) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (x i) (h i)

private def transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') :
    (S.choose j hj c).Index ≃ (S.choose j hj c').Index :=
  h ▸ Equiv.refl _

private theorem term_transport (S : System k b A) {j : ℕ} (hj : j < b)
    {c c' : Fin k → A j} (h : c = c') (u : (S.choose j hj c).Index) :
    (S.choose j hj c').term (transport S hj h u) = (S.choose j hj c).term u := by
  subst c'
  rfl

/-- The restricted histories are in bijection with the original histories on these leaves.
Corresponding profiles retain exactly the same physical state at the root. -/
theorem history_equiv (S : System k b A) (good : ∀ n, A n → Prop) (closed : Closed S good)
    (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    ∃ E : ((restrict S good closed).histories n hn x).Index ≃
        (S.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state n hn (eraseLeaves n x) (E q) =
        (state (S := restrict S good closed) n hn x q).val := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | succ n ih =>
    let H := restrict S good closed
    have hj : n ≤ b := by omega
    have hl : n < b := by omega
    choose f hf using fun i : Fin k => ih hj (x i)
    let children := Equiv.piCongrRight f
    let old (p : ∀ i, (H.histories n hj (x i)).Index) :=
      fun i => (state (S := H) n hj (x i) (p i)).val
    let new (p : ∀ i, (S.histories n hj (eraseLeaves n (x i))).Index) :=
      fun i => state (S := S) n hj (eraseLeaves n (x i)) (p i)
    have childEq (p : ∀ i, (H.histories n hj (x i)).Index) : old p = new (children p) :=
      funext fun i => (hf i (p i)).symm
    let fiber (p : ∀ i, (H.histories n hj (x i)).Index) :=
      transport S hl (childEq p)
    let E := Equiv.sigmaCongr (β₁ := fun p => (S.choose n hl (old p)).Index) (β₂ := fun p => (S.choose n hl (new p)).Index) children fiber
    exact ⟨E,fun ⟨p,u⟩ => term_transport S hl (childEq p) u⟩

section Physical

open Crossing PackedHistoryCircuit.Physical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (good : ∀ n, A n → Prop) (closed : Closed F.system good)

/-- Run exactly the original placed program on the subtype of physically bounded states. -/
noncomputable def boundedProgram : Program (B := B) e
    (fun n (x : {a // good n a}) => view n x.val) where
  step i c := F.step i (fun a => (c a).val)
  advance i c q := ⟨F.advance i (fun a => (c a).val) q,
    closed i.val i.isLt _ (fun a => (c a).property) q⟩
  tensor i c q := F.tensor i (fun a => (c a).val) q
  length i c q := F.length i (fun a => (c a).val) q
  concentration i c q := F.concentration i (fun a => (c a).val) q

/-- The codec of the bounded physical program requires room only on admissible child tuples. -/
theorem boundedProgram_fits {w : ℕ → ℕ}
    (room : ∀ (i : Fin b) (c : Fin k → A i.val), (∀ a, good i.val (c a)) →
      ∀ s, matchedBlocks F i c s < 2^w i.val) : Fits (boundedProgram F good closed) w :=
  fun i c s => room i _ (fun a => (c a).property) s

/-- Applying the physical state restriction preserves every branch of the genuine
tensor expansion on the original leaf tuple, including its entire root state. -/
theorem boundedProgram_history_equiv (n : ℕ) (hn : n ≤ b) (x : Leaves k {a // good 0 a} n) :
    let R := (boundedProgram F good closed).system
    ∃ E : (R.histories n hn x).Index ≃ (F.system.histories n hn (eraseLeaves n x)).Index,
      ∀ q, state (S := F.system) n hn (eraseLeaves n x) (E q) =
        (state (S := R) n hn x q).val :=
  history_equiv F.system good closed n hn x

end Physical
end PackedHistoryCircuit.Capacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowCircuit
section
/-!
# Boolean serializer for the old-band rectangles

Every reserved output row has a statically known kind and band. Its enable
bit uses only the old-row occupancy, old charge bit, and the band's matchedBand
flag. Empty matched intervals still own both hooks. Absent rows emit the
designated padding-site loop with width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Occupancy, old charge and endpoint orientation input pins. -/
inductive Flag | occupied | charged | positive deriving DecidableEq
instance : Fintype Flag := ⟨{.occupied,.charged,.positive}, by intro f; cases f <;> simp⟩

/-- Input words for one reserved row. Terminal words are the two seed-site addresses. -/
inductive Word | oldSrc | oldDst | span | terminalPos | terminalNeg | pad deriving DecidableEq
instance : Fintype Word := ⟨{.oldSrc,.oldDst,.span,.terminalPos,.terminalNeg,.pad}, by intro f; cases f <;> simp⟩

/-- Word columns of each candidate edge row. Its occupancy bit is emitted separately. -/
inductive Column | src | dst | width deriving DecidableEq
instance : Fintype Column := ⟨{.src,.dst,.width}, by intro f; cases f <;> simp⟩

/-- One fixed input block per candidate row. -/
abbrev Input (w : ℕ) := Flag ⊕ (Word × Fin w)

/-- Occupancy and three word-valued columns of one output row. -/
abbrev Output (w : ℕ) := Unit ⊕ (Column × Fin w)

/-- A tail and a residual band always remain in the old exterior. -/
def isPrefix {D : ℕ} : Band D → Bool
  | some (_,true) => true
  | _ => false

/-- Kind 0 is the old source hook, kind 1 the destination hook, kind 2 the retained cable. -/
def enabled (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) : Bool :=
  flag .occupied && (if kind.val = 2 then !(flag .charged && matchedBand) else flag .charged && matchedBand)

/-- Word columns of the physically occupied candidate, before the padding mux. -/
def activeWord (kind : Fin 3) (positive : Bool) (v : Word → ℕ) : Column → ℕ
  | .width => v .span
  | .src => if kind.val = 1 then v .oldDst else v .oldSrc
  | .dst => if kind.val = 2 then v .oldDst else
      if (if kind.val = 0 then positive else !positive) then v .terminalPos else v .terminalNeg

/-- Arithmetic specification of a serialized row, including all unused candidate holes. -/
def columnValue (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) (v : Word → ℕ) (column : Column) : ℕ :=
  if enabled kind matchedBand flag then activeWord kind (flag .positive) v column
  else if column = .width then 0 else v .pad

private def enableBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Expr (Input w) :=
  let matched := (.input (.inl .charged) : Expr (Input w)).and (.const matchedBand)
  (.input (.inl .occupied) : Expr (Input w)).and (if kind.val = 2 then matched.not else matched)

private def activeBit {w : ℕ} (kind : Fin 3) (column : Column) (i : Fin w) : Expr (Input w) :=
  let f (v : Word) : Expr (Input w) := .input (.inr (v,i))
  match column with
  | .width => f .span
  | .src => if kind.val = 1 then f .oldDst else f .oldSrc
  | .dst => if kind.val = 2 then f .oldDst else
      let flag : Expr (Input w) := .input (.inl .positive)
      mux (if kind.val = 0 then flag else flag.not) (f .terminalPos) (f .terminalNeg)

private def rowBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Output w → Expr (Input w)
  | .inl _ => enableBit kind matchedBand
  | .inr (c,i) => mux (enableBit kind matchedBand) (activeBit kind c i)
      (if c = .width then .const false else .input (.inr (.pad,i)))

private theorem enable_eval {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) :
    (enableBit kind matchedBand).eval z = enabled kind matchedBand (z ∘ Sum.inl) := by
  by_cases h : kind.val = 2 <;> simp [enableBit,enabled,h,StatementCircuit.Expr.eval]

private theorem active_eval {w : ℕ} (kind : Fin 3) (c : Column) (z : Input w → Bool) :
    value (fun i => (activeBit kind c i).eval z) =
      activeWord kind (z (.inl .positive)) (fun v => value (fun i => z (.inr (v,i)))) c := by
  cases c
  · by_cases hk : kind.val = 1 <;> simp [activeBit,activeWord,hk,StatementCircuit.Expr.eval]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₀ : kind.val = 0 <;> cases hpos : z (.inl .positive) <;>
      simp [activeBit,activeWord,h₂,h₀,hpos,mux_eval,StatementCircuit.Expr.eval]
  · rfl

private theorem row_value {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) (c : Column) :
    value (fun i => (rowBit kind matchedBand (.inr (c,i))).eval z) =
      columnValue kind matchedBand (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  have hzero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by
    induction n with | zero => rfl | succ n ih => simp [value, ih]
  cases hp : enabled kind matchedBand (z ∘ Sum.inl)
  · cases c <;> simp [rowBit,columnValue,mux_eval,enable_eval,hp,StatementCircuit.Expr.eval,hzero]
  · simpa only [rowBit,columnValue,mux_eval,enable_eval,hp,ite_true,Function.comp_apply] using active_eval kind c z

private theorem row_size {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Output w) :
    (rowBit kind matchedBand z).size ≤ 64 := by
  rcases z with _ | ⟨c,i⟩
  · by_cases h : kind.val = 2 <;> simp [rowBit,enableBit,h,StatementCircuit.Expr.size]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₁ : kind.val = 1 <;> by_cases h₀ : kind.val = 0 <;>
      cases c <;> simp [rowBit,enableBit,activeBit,h₂,h₁,h₀,mux,StatementCircuit.Expr.size]

variable {R σ : Type*} [Fintype R] [Fintype σ] {w : ℕ}

/-- Emit all padded rows on shared input pins. No gate list is replicated across bits of a cable. -/
noncomputable def frame (kind : R → Fin 3) (matchedBand : R → Bool)
    (source : Frame σ (R × Input w)) : Frame σ (R × Output w) :=
  source.step fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)

/-- Linear row-count bound with only a linear word-bit multiplier for the final mux stage. -/
theorem frame_size (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w)) :
    (frame kind matchedBand source).size ≤ source.size + Fintype.card R * (64*(1+3*w)) := by
  unfold frame
  have he := Frame.step_size_le source
    (fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)) 64
    (fun z => by simpa using row_size (kind z.1) (matchedBand z.1) z.2)
  have hc : Fintype.card Column = 3 := by decide
  simpa [Output,hc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he

/-- The shared-gate circuit returns exactly the specified occupancy and all three field words. -/
theorem frame_eval (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w))
    (x : σ → Bool) (r : R) :
    let z := fun i => source.eval x (r,i)
    (frame kind matchedBand source).eval x (r,.inl ()) = enabled (kind r) (matchedBand r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun i => (frame kind matchedBand source).eval x (r,.inr (c,i))) =
        columnValue (kind r) (matchedBand r) (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  simp only [frame,Frame.step_eval,StatementCircuit.Expr.eval_rename]
  exact ⟨enable_eval _ _ _, fun c => row_value _ _ _ c⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowCircuitCorrect
section
/-! # Coupling the Boolean row serializer to the sewn network

The numeric source data need only specify old cables present in the
directory. Terminal addresses are used only for charged matched prefixes.
The padding address is the actual reserved site for this candidate slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep Packing.Names
open scoped Classical

/-- Read the source or destination public site number or the width of an actual network cable. -/
def fieldAt {D N : ℕ} {P : Type*} {bits : P → ℕ} (L : Network D P bits)
    (sites : L.Site ↪ Fin N) (z : L.Edge) : Column → ℕ
  | .src => (sites (L.src z)).val
  | .dst => (sites (L.dst z)).val
  | .width => L.width z

variable {D m nSites nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (k : Fin 3) (r : Fin nEdges) (b : Band D) (flag : Flag → Bool) (v : Word → ℕ)

/-- Lookup data for one public candidate row, independent of the histogram branch. -/
structure Represents : Prop where
  /-- Occupancy of the old cable directory. -/
  occupied : flag .occupied = true ↔ r ∈ Set.range old
  /-- A cable is charged when its bin is present. -/
  charged : ∀ c, old c = r → flag .charged = (bin c).isSome
  /-- Orientation determines the terminal sign of each hook. -/
  orientation : ∀ c, old c = r → flag .positive = positive c
  /-- Public source site of the old cable. -/
  src : ∀ c, old c = r → v .oldSrc = (oldSite (p.layout.src c)).val
  /-- Public destination site of the old cable. -/
  dst : ∀ c, old c = r → v .oldDst = (oldSite (p.layout.dst c)).val
  /-- The span is the width of this band of the old cable. -/
  span : ∀ c, old c = r → v .span = (SeedIntervals.layout p.layout bin perm m).width (c,b)
  /-- The reserved padding-site address of this candidate. -/
  pad : v .pad = (siteRows e p oldSite seed (dummy (rowSlot (bandCandidate e nSeeds k r b)))).val
  /-- The two terminal addresses use the inverse direction permutation to recover the seed. -/
  terminal : ∀ c, old c = r → ∀ d, b = some (d,true) → ∀ a, bin c = some a → ∀ sign : Bool,
    v (if sign then .terminalPos else .terminalNeg) =
      (siteRows e p oldSite seed (.inr ⟨(perm d).symm a,.inr (.inl (d,sign))⟩)).val

/-- The numeric column at the candidate slot of the padded output on the given branch. -/
noncomputable abbrev paddedField (first : Fin D × Bool) (q : Counts e p bin perm) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  fieldAt (Packing.Names.layout L (outputRows e p bin perm positive first q old seed) dummy)
    (siteRows e p oldSite seed) (rowSlot (bandCandidate e nSeeds k r b))

variable {e p bin perm positive oldSite old seed dummy k r b flag v}

private theorem prefix_iff (b : Band D) : isPrefix b = true ↔ ∃ d, b = some (d,true) := by
  rcases b with _ | ⟨d,s⟩
  · simp [isPrefix]
  · cases s <;> simp [isPrefix]

/-- The Boolean enable bit detects membership in the range of the actual sewn output's names. -/
theorem Represents.enabled_iff
    (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v) :
    enabled k (isPrefix b) flag = true ↔ bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) := by
  rw [bandCandidate_mem_iff]
  by_cases hr : r ∈ Set.range old
  · obtain ⟨c,rfl⟩ := hr
    have hch := h.charged c rfl
    have ho := h.occupied.mpr ⟨c,rfl⟩
    have hs : (c,b) ∈ (partition p.layout bin perm m).selected ↔ (bin c).isSome = true ∧ isPrefix b = true := by
      rw [selected_iff, prefix_iff]
    simp only [old.injective.eq_iff, exists_eq_left, hs, enabled, ho, Bool.true_and, hch]
    fin_cases k <;> cases (bin c).isSome <;> cases isPrefix b <;> decide
  · have hf : flag .occupied = false := by simpa only [Bool.not_eq_true] using h.occupied.not.mpr hr
    simp only [enabled,hf,Bool.false_and,Bool.false_eq_true,false_iff]
    exact fun ⟨c,hc,_⟩ => hr ⟨c,hc⟩

private theorem paddedField_occupied (first : Fin D × Bool) (q : Counts e p bin perm)
    (z : EdgeShape e p bin perm) (hz : edgeRows e p bin perm old seed z = bandCandidate e nSeeds k r b)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (col : Column) :
    paddedField e p bin perm positive oldSite old seed dummy k r b first q col =
      fieldAt (output e p bin perm positive first q).layout (siteRows e p oldSite seed) z col := by
  let L := (output e p bin perm positive first q).layout
  let rows := outputRows e p bin perm positive first q old seed
  have hi : rowSlot (bandCandidate e nSeeds k r b) = slot L rows z := congrArg rowSlot hz.symm
  dsimp only [paddedField]
  rw [hi]
  cases col with
  | src => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (src_slot L rows dummy z)
  | dst => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (dst_slot L rows dummy z)
  | width => exact width_slot L rows dummy z

private theorem active_retained (h : Represents e p bin perm positive oldSite old seed dummy 2 r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (c : p.layout.Edge) (hr : old c = r)
    (hn : (c,b) ∉ (partition p.layout bin perm m).selected) (col : Column) :
    activeWord 2 (flag .positive) v col = paddedField e p bin perm positive oldSite old seed dummy 2 r b first q col := by
  let z : {z : (SeedIntervals.layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} := ⟨(c,b),hn⟩
  have hz := retained_candidate e p bin perm old seed z
  rw [paddedField_occupied first q (.inr (.inl z)) (hz.trans (congrArg (fun j => bandCandidate e nSeeds 2 j b) hr))]
  cases col with
  | src => exact h.src c hr
  | dst => exact h.dst c hr
  | width => exact h.span c hr

private theorem active_hook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) (hr : old c.val = r)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r (some (d,true)) flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r
        (some (d,true)) first q col := by
  let z := seedHook e p bin perm a d c source
  let t := partition p.layout bin perm m
  let u := t.includeEdge a (prefixEdge p.layout bin perm m a d c).val
  have hn : edgeRows e p bin perm old seed z =
      bandCandidate e nSeeds (if source then 0 else 1) r (some (d,true)) := by
    subst r
    cases source
    · exact (hook_candidate e p bin perm old seed u).2
    · exact (hook_candidate e p bin perm old seed u).1
  rw [paddedField_occupied first q z hn]
  obtain ⟨hs,hd,hw⟩ := hook_fields e p bin perm positive first q (fun a => (seed a).val) a d c source
  cases col with
  | width =>
    exact (h.span c.val hr).trans ((descriptor_width p.layout bin perm m (fun a => (seed a).val) c _).trans hw.symm)
  | src =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.src z)).val
    rw [hs]
    cases source
    · exact h.dst c.val hr
    · exact h.src c.val hr
  | dst =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.dst z)).val
    rw [hd]
    have hp := h.orientation c.val hr
    have hterm := h.terminal c.val hr d rfl (perm d a) c.property
    simp only [Equiv.symm_apply_apply] at hterm
    cases source <;> cases hc : positive c.val <;> rw [hc] at hp
    all_goals rw [hp]
    all_goals first | exact hterm true | exact hterm false

private theorem active_selected (source : Bool) (c : p.layout.Edge) (hr : old c = r)
    (hs : (c,b) ∈ (partition p.layout bin perm m).selected)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b first q col := by
  obtain ⟨hch,d,rfl⟩ := (selected_iff p bin perm c b).mp hs
  cases ha : bin c with
  | none => simp [ha] at hch
  | some a =>
    let u : {u : p.layout.Edge // bin u = some (perm d ((perm d).symm a))} :=
      ⟨c, by simpa only [Equiv.apply_symm_apply] using ha⟩
    exact active_hook ((perm d).symm a) d u source hr h first q col

/-- The serializer reproduces the occupancy bit and all three numeric fields of every old-band
candidate on every histogram branch, including padding loops and zero-width selected hooks. -/
theorem Represents.correct (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) :
    (enabled k (isPrefix b) flag = true ↔
      bandCandidate e nSeeds k r b ∈ Set.range (outputRows e p bin perm positive first q old seed)) ∧
    ∀ col, columnValue k (isPrefix b) flag v col =
      paddedField e p bin perm positive oldSite old seed dummy k r b first q col := by
  refine ⟨h.enabled_iff, fun col => ?_⟩
  by_cases active : enabled k (isPrefix b) flag = true
  · rw [columnValue,ite_eq_left active]
    obtain ⟨c,hr,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp (h.enabled_iff.mp active)
    fin_cases k
    · exact active_selected true c hr (hkind.mpr (by decide)) h first q col
    · exact active_selected false c hr (hkind.mpr (by decide)) h first q col
    · exact active_retained h first q c hr (fun hs => (by decide : ¬(2 : Fin 3).val < 2) (hkind.mp hs)) col
  · rw [columnValue,ite_eq_right active]
    have hn := (bandCandidate_mem_iff e p bin perm old seed k r b).not.mp (h.enabled_iff.not.mp active)
    obtain ⟨hs,hd,hw⟩ := bandCandidate_hole e p bin perm old seed positive first q dummy k r b hn
    cases col with
    | src => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hs.symm)
    | dst => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hd.symm)
    | width => exact hw.symm

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNode
section
/-! # One shared bottom-up circuit node of an adaptive public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

/-- Every compiled state carries its subtree validity wire. -/
abbrev Result (U : Type) := U ⊕ Unit

/-- Actual child state pins and static local profile guesses. -/
abbrev LocalPins (k : ℕ) (U G : Type) := (Fin k × U) ⊕ G

private abbrev NodePins (k : ℕ) (U G : Type) := (Fin k × Result U) ⊕ G

private def statePin : LocalPins k U G → NodePins k U G :=
  Sum.elim (fun j => .inl (j.1,.inl j.2)) Sum.inr

private def validExpr : Expr (NodePins k U G ⊕ Result V) :=
  .and (.input (.inr (.inr ()))) (every (fun i : Fin k => .input (.inl (.inl (i,.inr ())))))

private noncomputable def post : Frame (NodePins k U G ⊕ Result V) (Result V) :=
  (((Frame.initial id).step (fun _ : Unit => validExpr)).withInput).select
    (Sum.elim (fun u => .inl (.inr (.inl u))) Sum.inr)

private noncomputable def node (f : Frame (LocalPins k U G) (Result V)) :
    Frame (NodePins k U G) (Result V) :=
  post.subst (f.subst (Frame.initial statePin)).withInput

private theorem node_state (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) (v : V) :
    (node f).eval z (.inl v) = f.eval (z ∘ statePin) (.inl v) := by
  have he : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp [node,post,he]

private theorem node_flag (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) :
    (node f).eval z (.inr ()) = true ↔
      (∀ i, z (.inl (i,.inr ())) = true) ∧ f.eval (z ∘ statePin) (.inr ()) = true := by
  let u := (f.subst (Frame.initial statePin)).withInput.eval z
  have hi : (Frame.initial (id : NodePins k U G ⊕ Result V → _)).eval u = u := funext (Frame.initial_eval id u)
  have hf : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp only [node, Frame.subst_eval]
  change post.eval u (.inr ()) = true ↔ _
  simp [post,hi,validExpr,StatementCircuit.Expr.eval,every_eval,u,hf,and_comm]

private theorem node_size (f : Frame (LocalPins k U G) (Result V)) : (node f).size ≤ f.size + 2*k+3 := by
  have hh := every_size (fun i : Fin k => (StatementCircuit.Expr.input (.inl (.inl (i,.inr ()))) : Expr (NodePins k U G ⊕ Result V)))
    1 (fun _ => le_rfl)
  have hv : (validExpr (k := k) (U := U) (V := V) (G := G)).size ≤ 2*k+3 := by
    simp only [validExpr, StatementCircuit.Expr.size]
    omega
  have h := Frame.step_size_le (Frame.initial (id : NodePins k U G ⊕ Result V → _)) (fun _ : Unit => validExpr)
    _ (fun _ => hv)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [node, post, Frame.subst_size, Frame.withInput_size, Frame.select_size, Frame.initial_size,
    Nat.zero_add, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- Concatenate child fragments once, exposing all of their gate references. -/
noncomputable def gather (children : Fin k → Frame σ (Result U)) : Frame σ (Fin k × Result U) :=
  ((Crossing.exists_parallelFrames (out := fun _ : Fin k => Result U) children).choose).select
    fun p => ⟨p.1,p.2⟩

theorem gather_eval (children : Fin k → Frame σ (Result U)) (x : σ → Bool) (p : Fin k × Result U) :
    (gather children).eval x p = (children p.1).eval x p.2 := by
  rw [gather,Frame.select_eval]
  exact (Crossing.exists_parallelFrames children).choose_spec.2 x p.1 p.2

theorem gather_size (children : Fin k → Frame σ (Result U)) :
    (gather children).size ≤ 1 + ∑ i, (children i).size := by
  rw [gather,Frame.select_size]
  exact (Crossing.exists_parallelFrames children).choose_spec.1

private noncomputable def sources (children : Fin k → Frame σ (Result U)) (guess : G → σ) :
    Frame σ (NodePins k U G) :=
  (gather children).withInput.select (Sum.elim Sum.inr (fun g => .inl (guess g)))

/-- Apply the actual local transform and profile check to the already computed child states.
Retaining child references makes the gate count additive over the children. -/
noncomputable def combine (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : Frame σ (Result V) := (node f).subst (sources children guess)

private theorem sources_state (children : Fin k → Frame σ (Result U)) (guess : G → σ) (x : σ → Bool) :
    (sources children guess).eval x ∘ statePin =
      Sum.elim (fun p : Fin k × U => (children p.1).eval x (.inl p.2)) (x ∘ guess) := by
  funext j
  cases j <;> simp [sources,statePin,Function.comp_def,gather_eval]

theorem combine_state (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) (u : V) :
    (combine f children guess).eval x (.inl u) =
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inl u) := by
  rw [combine, Frame.subst_eval, node_state, sources_state]

theorem combine_flag (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) :
    (combine f children guess).eval x (.inr ()) = true ↔
      (∀ i, (children i).eval x (.inr ()) = true) ∧
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inr ()) = true := by
  rw [combine, Frame.subst_eval, node_flag, sources_state]
  simp [sources,gather_eval]

theorem combine_size (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : (combine f children guess).size ≤ (∑ i, (children i).size) + f.size + (2*k+4) := by
  rw [combine, Frame.subst_size, sources, Frame.select_size, Frame.withInput_size]
  have h₁ := gather_size children
  have h₂ := node_size f
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCircuit
section
/-! # An actual bottom-up Boolean circuit over all public shortening rounds

The input consists of the original free wires and a static array of guessed
profile slots. Each subtree is evaluated exactly once. Its output state and
acceptance bit are fed into the existing local frame for the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n : ℕ} {σ : Type*} [Fintype σ] {k b : ℕ} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- The per-round physical state transform and local validity bit. -/
abbrev Steps (k b : ℕ) (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] :=
  ∀ n, n < b → Frame (LocalPins k (W n) (G n)) (Result (W (n+1)))

/-- A leaf frame attached to its original inputs with a true validity wire. -/
private noncomputable def leaf (f : Frame σ (W 0)) : Frame (σ ⊕ Slot k G 0) (Result (W 0)) :=
  Crossing.parallelFrame (f.subst (Frame.initial Sum.inl))
    ((Frame.initial (id : σ ⊕ Slot k G 0 → _)).step (fun _ : Unit => .const true))

private def restrict (n : ℕ) (i : Fin k) : σ ⊕ Slot k G n → σ ⊕ Slot k G (n+1) :=
  Sum.elim Sum.inl (fun g => .inr (.inl (i,g)))

/-- A child node reads its own disjoint profile slots. -/
def childGuess (g : Slot k G (n+1) → Bool) (i : Fin k) (j : Slot k G n) : Bool := g (.inl (i,j))

/-- Guesses at the current node are shared inputs to its physical layout transform. -/
def nodeGuess (g : Slot k G (n+1) → Bool) (j : G n) : Bool := g (.inr j)

variable (step : Steps k b W G)

/-- Compile the ordered finite history tree. Only physical nodes contribute gate lists.
Alternative profiles are runtime inputs to the same fragment. -/
noncomputable def compile : (n : ℕ) → n ≤ b → Leaves k (Frame σ (W 0)) n →
    Frame (σ ⊕ Slot k G n) (Result (W n))
  | 0, _, f => leaf f
  | n+1, hn, fs => combine (step n (by omega))
      (fun i => (compile n (by omega) (fs i)).subst (Frame.initial (restrict n i))) (fun g => .inr (.inr g))

/-- Read a compiled subtree's physical output state. -/
noncomputable def output (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) (w : W n) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inl w)

/-- Read a compiled subtree's single validity flag. -/
noncomputable def flag (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n)
    (x : σ → Bool) (g : Slot k G n → Bool) :=
  (compile step n hn fs).eval (Sum.elim x g) (.inr ())

theorem output_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    output step 0 (Nat.zero_le b) f x g = f.eval x := by
  have h : (Frame.initial (Sum.inl : σ → σ ⊕ Slot k G 0)).eval (Sum.elim x g) = x := funext fun j => Frame.initial_eval _ _ j
  funext j
  simp [output,compile,leaf,h]

theorem flag_zero (f : Frame σ (W 0)) (x : σ → Bool) (g : Slot k G 0 → Bool) :
    flag step 0 (Nat.zero_le b) f x g = true := by
  simp [flag,compile,leaf,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval]

private theorem restrict_eval (n : ℕ) (i : Fin k) (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    (Frame.initial (restrict n i)).eval (Sum.elim x g) = Sum.elim x (childGuess g i) := by
  funext p
  cases p <;> simp [restrict, childGuess]
  rfl

/-- Live local inputs at a nonleaf, expressed in terms of its already computed child outputs. -/
noncomputable def localInput (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) : LocalPins k (W n) (G n) → Bool :=
  Sum.elim (fun p => output step n (by omega) (fs p.1) x (childGuess g p.1) p.2) (nodeGuess g)

theorem output_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) (w : W (n+1)) :
    output step (n+1) hn fs x g w = (step n hn).eval (localInput step n hn fs x g) (.inl w) := by
  simp only [output,compile,combine_state,Frame.subst_eval,restrict_eval,localInput]
  rfl

theorem flag_succ (n : ℕ) (hn : n+1 ≤ b) (fs : Leaves k (Frame σ (W 0)) (n+1))
    (x : σ → Bool) (g : Slot k G (n+1) → Bool) :
    flag step (n+1) hn fs x g = true ↔
      (∀ i, flag step n (by omega) (fs i) x (childGuess g i) = true) ∧
      (step n hn).eval (localInput step n hn fs x g) (.inr ()) = true := by
  simp only [flag,compile,combine_flag,Frame.subst_eval,restrict_eval,localInput,output]
  rfl

/-- A property holds at every bottom bundle in an ordered tree. -/
def everyLeaf {T : Type*} (test : T → Prop) : (n : ℕ) → Leaves k T n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, everyLeaf test n (a i)

/-- The per-node physical frames and initial bundles give the cost of the full DAG, with
no factor depending on the number of profile assignments. -/
theorem compile_size (n : ℕ) (hn : n ≤ b) (fs : Leaves k (Frame σ (W 0)) n) (L M : ℕ)
    (hl : everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) n fs)
    (hm : ∀ j (hj : j<n), (step j (lt_of_lt_of_le hj hn)).size + (2*k+4) ≤ M) :
    (compile step n hn fs).size ≤ historyTreeCost k (L+1) M n := by
  induction n with
  | zero =>
    change fs.size ≤ L at hl
    have hc := Frame.step_size_le (Frame.initial (id : σ ⊕ Slot k G 0 → _)) (fun _ : Unit => .const true) 1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_unit, one_mul, zero_add] at hc
    let f : Frame σ (W 0) := fs
    change (leaf (k := k) (G := G) f).size ≤ L+1
    simp only [leaf,Crossing.parallelFrame_size,Frame.subst_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add hl hc
  | succ n ih =>
    let hs (i : Fin k) := (compile step n (by omega) (fs i)).subst (Frame.initial (restrict n i))
    have hchild (i : Fin k) : (hs i).size ≤ historyTreeCost k (L+1) M n := by
      simpa [hs] using ih (by omega) (fs i) (hl i) (fun j hj => hm j (by omega))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hchild i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    apply (combine_size (step n hn) hs (fun g => .inr (.inr g))).trans
    simp only [historyTreeCost, Nat.add_assoc]
    exact Nat.add_le_add hsum (hm n (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
section
/-! # Sharing the physical pass between the successor directory and retained records

Both consumers read the very same selected motions, measured widths, and
count words. The retained-record emitter may also query any successor row.
The source and the checked geometry are evaluated once. All old immutable
record references can be exposed alongside the newly appended words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- One shared state update. The geometric validity bit remains at the outer
flag position, and the immutable output words occupy the second state bank. -/
noncomputable def joint : Frame σ ((Geo ⊕ Word) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) Sum.inr)
    (Sum.inl ∘ Sum.inr ∘ Sum.inr))).subst (geometry.withInput.subst source)

/-- The complete common front-end and selected geometry are each charged only once. -/
theorem joint_size : (joint source geometry emit).size = source.size + geometry.size + emit.size := by
  simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.select_size]

/-- Geometry and guard have exactly the values obtained before appending local records. -/
theorem joint_geometry (x : σ → Bool) (z : Geo) :
    (joint source geometry emit).eval x (.inl (.inl z)) = geometry.eval (source.eval x) (.inl z) := by
  simp [joint,Frame.subst_eval]

/-- The physical bank guard survives the addition of local payload words unchanged. -/
theorem joint_flag (x : σ → Bool) :
    (joint source geometry emit).eval x (.inr ()) = geometry.eval (source.eval x) (.inr ()) := by
  simp [joint,Frame.subst_eval]

/-- Each appended record sees exactly the evaluated pre-cut inputs and post-cut directory,
including the flag if the emitter uses it for invalid profiles. -/
theorem joint_words (x : σ → Bool) (z : Word) :
    (joint source geometry emit).eval x (.inl (.inr z)) =
      emit.eval (Sum.elim (source.eval x) (geometry.eval (source.eval x))) z := by
  simp only [joint,Frame.subst_eval,Frame.select_eval,Sum.elim_inl,Sum.elim_inr,Frame.withInput_eval_inr]
  congr 1
  funext j
  cases j <;> simp

variable {Old New : Type*} [Fintype Old] [Fintype New]

/-- Output all old immutable references and the new words. Selecting old references
from the common state incurs no extra gate and preserves exact readback. -/
noncomputable def append (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    Frame (Pre ⊕ (Geo ⊕ Unit)) (Old ⊕ New) :=
  fresh.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ old) Sum.inr)

/-- All additional work in this immutable append is the work of the new-record writer. -/
theorem append_size (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    (append old fresh).size = fresh.size := by simp [append]

/-- The complete append returns the prior record unchanged on each of its old slots. -/
theorem append_old (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : Old) : (append old fresh).eval x (.inl z) = x (.inl (old z)) := by
  simp [append]

/-- Each new slot reads the actual newly generated record word. -/
theorem append_new (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : New) : (append old fresh).eval x (.inr z) = fresh.eval x z := by
  simp [append]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCorrect
section
/-! # Every accepted circuit transcript is one and only one adaptive tensor history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Physical state representation at a given round. A relation permits irrelevant padding
registers, whereas profile guess pins themselves have a unique canonical encoding. -/
abbrev Represents (A : ℕ → Type*) (W : ℕ → Type) := ∀ n, (W n → Bool) → A n → Prop

/-- The local per-round compiler checks exactly the actual term words and writes the successor
layout represented by that term. Both fields are stated on all valid child representations. -/
structure LocalCorrect (C : Codec S G) (rep : Represents A W) (step : Steps k b W G) : Prop where
  /-- The local guard accepts precisely the images of the profile indices. -/
  valid : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool),
    (∀ i, rep n (y i) (c i)) →
    ((step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
      ∃ q, g = C.word n hn c q)
  /-- The implemented state on every accepted local term is the successor specified by the system. -/
  next : ∀ n (hn : n<b) (c : Fin k → A n) (y : Fin k → W n → Bool) (g : G n → Bool)
    (q : (S.choose n hn c).Index), (∀ i, rep n (y i) (c i)) → g = C.word n hn c q →
    rep (n+1) (fun j => (step n hn).eval (Sum.elim (fun p => y p.1 p.2) g) (.inl j)) ((S.choose n hn c).term q)

variable {σ : Type*} [Fintype σ] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)

/-- The actual circuits preparing the bottom bundles compute their respective leaf states. -/
def LeafState (x : σ → Bool) : (n : ℕ) → Leaves k (A 0) n → Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, f => rep 0 (f.eval x) a
  | n+1, a, fs => ∀ i, LeafState x n (a i) (fs i)

/-- Soundness and completeness together with the state at every node. In particular an invalid
ancestor cannot certify a transcript containing a malformed profile further down the tree. -/
theorem semantics (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (g : Slot k G n → Bool) :
    (flag step n hn fs x g = true ↔ ∃ q, g = encode C n hn a q) ∧
      ∀ q, g = encode C n hn a q → rep n (output step n hn fs x g) (state n hn a q) := by
  induction n with
  | zero =>
    constructor
    · exact ⟨fun _ => ⟨PUnit.unit, funext fun z => z.elim⟩, fun _ => flag_zero step fs x g⟩
    · intro q _
      rw [show output step 0 hn fs x g = fs.eval x from output_zero step fs x g]
      exact hl
  | succ n ih =>
    have hs (i : Fin k) := ih (by omega) (a i) (fs i) (hl i) (childGuess g i)
    let H (i : Fin k) := S.histories n (by omega) (a i)
    let y (i : Fin k) := output step n (by omega) (fs i) x (childGuess g i)
    let vals (c : ∀ i, (H i).Index) (i : Fin k) := state n (by omega) (a i) (c i)
    have splitC (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) (i : Fin k) :
        childGuess g i = encode C n (by omega) (a i) (q.1 i) := funext (fun j => congrFun he (.inl (i,j)))
    have splitG (q : (S.histories (n+1) hn a).Index) (he : g = encode C (n+1) hn a q) :
        nodeGuess g = C.word n hn (vals q.1) q.2 := funext (fun j => congrFun he (.inr j))
    constructor
    · rw [flag_succ]
      constructor
      · rintro ⟨children,root⟩
        choose c hc using fun i => (hs i).1.mp (children i)
        have reps (i) : rep n (y i) (vals c i) := (hs i).2 (c i) (hc i)
        obtain ⟨q,hq⟩ := (correct.valid n hn (vals c) y (nodeGuess g) reps).mp root
        refine ⟨⟨c,q⟩,?_⟩
        funext j
        rcases j with ⟨i,l⟩ | l
        · exact congrFun (hc i) l
        · exact congrFun hq l
      · rintro ⟨q,he⟩
        have hchild (i) := splitC q he i
        have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (hchild i)
        exact ⟨fun i => (hs i).1.mpr ⟨q.1 i, hchild i⟩,
          (correct.valid n hn (vals q.1) y (nodeGuess g) reps).mpr ⟨q.2,splitG q he⟩⟩
    · intro q he
      have reps (i) : rep n (y i) (vals q.1 i) := (hs i).2 (q.1 i) (splitC q he i)
      have hout : output step (n+1) hn fs x g = fun j =>
          (step n hn).eval (Sum.elim (fun p => y p.1 p.2) (nodeGuess g)) (.inl j) := funext (output_succ step n hn fs x g)
      rw [hout]
      exact correct.next n hn (vals q.1) y (nodeGuess g) q.2 reps (splitG q he)

/-- Bijection from the genuine dependent histories to exactly the accepted static guesses. -/
noncomputable def acceptedEquiv (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) :
    (S.histories n hn a).Index ≃ {g : Slot k G n → Bool // flag step n hn fs x g = true} :=
  let f := fun q : (S.histories n hn a).Index => (⟨encode C n hn a q,
    (semantics C rep step correct n hn a fs x hl _).1.mpr ⟨q,rfl⟩⟩ :
      {g : Slot k G n → Bool // flag step n hn fs x g = true})
  Equiv.ofBijective f ⟨fun _ _ he => encode_injective C n hn a (congrArg Subtype.val he),
    fun g => by
      obtain ⟨q,hq⟩ := (semantics C rep step correct n hn a fs x hl g.val).1.mp g.property
      exact ⟨q,Subtype.ext hq.symm⟩⟩

/-- The public assignment attached to a history is its recursively encoded word. -/
theorem acceptedEquiv_word (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b)
    (a : Leaves k (A 0) n) (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool)
    (hl : LeafState rep x n a fs) (q : (S.histories n hn a).Index) :
    ((acceptedEquiv C rep step correct n hn a fs x hl) q).val = encode C n hn a q := rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
