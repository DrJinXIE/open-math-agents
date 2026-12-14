-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedTapeWindow
import OAI.Fused.B0014
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameEncoding
import OAI.Fused.B0081x4
import OAI.Fused.B0081x1

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedCellCircuit
section
/-! # Boolean circuit for a tape-window cell

Each indicator for the new symbol reads the three possible predecessor
positions. Work tapes write at the old head before moving, and an inactive
work tape returns the blank symbol.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine ExactQuantumFactoring

private def selectDirection {a : ℕ} (sel data : Direction → BooleanNetwork a 1) :
    BooleanNetwork a 1 :=
  ((sel .left).band (data .left)).bor
    (((sel .stay).band (data .stay)).bor ((sel .right).band (data .right)))

private theorem eval_selectDirection {a : ℕ} (sel data : Direction → BooleanNetwork a 1)
    (x : Fin a → Bool) (d : Direction)
    (hs : ∀ k, (sel k).eval x 0 = decide (d = k)) :
    (selectDirection sel data).eval x 0 = (data d).eval x 0 := by
  cases d <;> simp [selectDirection, hs]

private theorem count_selectDirection {a C : ℕ} (sel data : Direction → BooleanNetwork a 1)
    (hs : ∀ d, (sel d).net.count ≤ C) (hd : ∀ d, (data d).net.count ≤ C) :
    (selectDirection sel data).net.count ≤ 6 * C + 11 := by
  simp only [selectDirection, BooleanNetwork.count_bor, BooleanNetwork.count_band]
  grind

variable {n a r : ℕ}
    (previous : Option (Fin n) → Cell (r+1) → Symbol → BooleanNetwork a 1)
    (inputMove : Direction → BooleanNetwork a 1)
    (workMove : Fin n → Direction → BooleanNetwork a 1)
    (workWrite : Fin n → Symbol → BooleanNetwork a 1)
    (active : Fin n → BooleanNetwork a 1)

/-- One next-cell indicator, addressed by tape, window index and symbol. -/
def cellUpdateNet (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    BooleanNetwork a 1 :=
  match tape with
  | none => selectDirection inputMove (fun d => previous none (Cell.previous d i) sym)
  | some j =>
    (active j).mux (selectDirection (workMove j) (fun d =>
      if (Cell.previous d i).position = 0 then workWrite j sym
      else previous (some j) (Cell.previous d i) sym)) (.constant (decide (.blank = sym)))

/-- One-hot control and predecessor-cell inputs implement the selected transition. -/
theorem eval_cellUpdateNet (x : Fin a → Bool) (f : Frame n (r+1)) (m : Move n)
    (tapes : Fin (n+1))
    (hp : ∀ t k v, (previous t k v).eval x 0 = decide (f.cells t k = v))
    (hi : ∀ d, (inputMove d).eval x 0 = decide (m.inputMove = d))
    (hm : ∀ j d, (workMove j d).eval x 0 = decide ((m.work j).2 = d))
    (hw : ∀ j v, (workWrite j v).eval x 0 = decide ((m.work j).1 = v))
    (ha : ∀ j, (active j).eval x 0 = decide (j.val < tapes.val))
    (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    (cellUpdateNet previous inputMove workMove workWrite active tape i sym).eval x 0 =
      decide ((f.advance (m.transition tapes)).cells tape i = sym) := by
  cases tape with
  | none =>
    simp only [cellUpdateNet, Frame.advance, Move.transition, eval_selectDirection _ _ x _ hi]
    exact hp none _ sym
  | some j =>
    simp only [cellUpdateNet, BooleanNetwork.eval_mux, BooleanNetwork.eval_constant,
      ha, Frame.advance, Move.transition]
    by_cases hj : j.val < tapes.val
    · simp only [hj, activeList, List.getElem?_ofFn]
      rw [eval_selectDirection _ _ x _ (hm j)]
      simp only [decide_true, ite_true, dite_true, Fin.castLE_mk]
      by_cases hc : i.position + (m.work j).2.offset = 0
      · simpa [hc] using hw j sym
      · simpa [hc] using hp (some j) (Cell.previous (m.work j).2 i) sym
    · simp [hj, activeList]

/-- The cost of one updated cell depends only on the costs of its inputs. -/
theorem count_cellUpdateNet (C : ℕ)
    (hp : ∀ t k v, (previous t k v).net.count ≤ C)
    (hi : ∀ d, (inputMove d).net.count ≤ C)
    (hm : ∀ j d, (workMove j d).net.count ≤ C)
    (hw : ∀ j v, (workWrite j v).net.count ≤ C)
    (ha : ∀ j, (active j).net.count ≤ C)
    (tape : Option (Fin n)) (i : Cell r) (sym : Symbol) :
    (cellUpdateNet previous inputMove workMove workWrite active tape i sym).net.count ≤
      24 * (C + 1) := by
  cases tape with
  | none =>
    have h := count_selectDirection inputMove (fun d => previous none (Cell.previous d i) sym)
      hi (fun _ => hp _ _ _)
    exact h.trans (by omega)
  | some j =>
    let data (d : Direction) := if (Cell.previous d i).position = 0 then workWrite j sym
      else previous (some j) (Cell.previous d i) sym
    have hd (d : Direction) : (data d).net.count ≤ C := by
      by_cases hc : (Cell.previous d i).position = 0
      · have he : data d = workWrite j sym := by simp only [data, hc, ite_true]
        rw [he]
        exact hw j sym
      · have he : data d = previous (some j) (Cell.previous d i) sym := by
          simp only [data, hc, ite_false]
        rw [he]
        exact hp _ _ _
    have h := count_selectDirection (workMove j) data (hm j) hd
    change ((active j).mux (selectDirection (workMove j) data)
      (.constant (decide (Symbol.blank = sym)))).net.count ≤ _
    simp only [BooleanNetwork.count_mux, BooleanNetwork.count_constant]
    have := ha j
    omega

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameCircuit
section
/-! # Boolean circuit for one complete signed-machine tableau row

The table lookup uses the old control state and tape heads. Each candidate
transition computes one requested bit of the narrower row, and the priority
lookup selects the first matching instruction. An unmatched rule or a one
bit on a forced tick halts the run with zero. A halted run accepts only
subsequent zero padding.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram

open SignedMachine ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
variable {a n r : ℕ}

private def haltBit (o : Output) (w : FrameWire n r) : BooleanNetwork a 1 :=
  constant ((Frame.halted n r o).encode w)

private def moveBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (j : Fin n) (p : Bool)
    (w : FrameWire n r) : BooleanNetwork a 1 :=
  match w with
  | .inl (.inl _) => constant false
  | .inl (.inr state) => A.state j p state
  | .inr (t,i,s) => cellUpdateNet (fun t k s => prev (.inr (t,k,s)))
      (A.inputMove j p) (A.workMove j p) (A.workWrite j p) W.tapeActive t i s

private def rowBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (j : Fin n) (w : FrameWire n r) : BooleanNetwork a 1 :=
  let immediate := mux (A.out j .zero) (haltBit .zero w)
    (mux (A.out j .pos) (haltBit .pos w) (haltBit .neg w))
  let d := moveBit prev W A j false w
  let b := moveBit prev W A j true w
  mux (A.kind j 0) (mux choice (haltBit .zero w) immediate)
    (mux (A.kind j 1) (mux choice (haltBit .zero w) d) (mux choice b d))

/-- A circuit for one requested output bit of a machine tick, including
previously halted configurations and a missing table row. -/
def frameTickBit (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (w : FrameWire n r) : BooleanNetwork a 1 :=
  mux (prev (.inl (.inl .zero))) (haltBit .zero w) <|
    mux (prev (.inl (.inl .pos))) (mux choice (haltBit .zero w) (haltBit .pos w)) <|
      mux (prev (.inl (.inl .neg))) (mux choice (haltBit .zero w) (haltBit .neg w))
        (lookupBitNet W (fun j => rowBit prev W A choice j w) ((Frame.halted n r .zero).encode w))

/-- The complete new row is collected in the same one-hot wire format as
the preceding configuration. -/
def frameStepNet (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) :
    BooleanNetwork a (Fintype.card (FrameWire n r)) :=
  framePack (frameTickBit prev W A choice)

/-- Soundness of the state/head key tests is needed only when the old
configuration is running. The encoded program contains bounded states. -/
def Frame.lookupAgrees (f : Frame n (r+1)) (t : Table n) (x : Fin a → Bool)
    (W : LookupSignals n a) : Prop :=
  ∀ q, f.control = .inr q → ∃ hq : q < n+1,
    W.Agrees x t ⟨q,hq⟩ (f.cells none (Cell.center (r+1)))
      (fun j => f.cells (some j) (Cell.center (r+1)))

private theorem moveBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (x : Fin a → Bool) (t : Table n)
    (f : Frame n (r+1)) (ha : A.Agrees x t)
    (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (ht : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val))
    (j : Fin n) (p : Bool) (w : FrameWire n r) :
    (moveBit prev W A j p w).eval x 0 =
      (f.advance (((t.row j).next p).transition t.tapes)).encode w := by
  rcases w with (o | state) | ⟨tape,i,s⟩
  · simp [moveBit, Frame.encode, Frame.advance]
  · simp [moveBit, Frame.encode, Frame.advance, Move.transition, ha.state, Fin.ext_iff]
  · exact eval_cellUpdateNet _ _ _ _ _ x f ((t.row j).next p) t.tapes
      (fun t k s => hp (.inr (t,k,s)))
      (ha.inputMove j p) (ha.workMove j p) (ha.workWrite j p) ht tape i s

private theorem rowBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1)) (ha : A.Agrees x t)
    (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (ht : ∀ j, (W.tapeActive j).eval x 0 = decide (j.val < t.tapes.val))
    (j : Fin n) (w : FrameWire n r) :
    (rowBit prev W A choice j w).eval x 0 =
      (f.applyAction (choice.eval x 0) (some ((t.row j).action t.tapes))).encode w := by
  have hm := moveBit_eval prev W A x t f ha hp ht j
  simp only [rowBit, eval_mux, haltBit, eval_constant, ha.kind, ha.out, hm, Row.action]
  by_cases h₀ : (t.row j).kind = 0
  · cases ho : (t.row j).out <;> cases hc : choice.eval x 0 <;> simp [h₀,Frame.applyAction]
  · by_cases h₁ : (t.row j).kind = 1 <;> cases hc : choice.eval x 0 <;> simp [h₀,h₁,Frame.applyAction]

theorem frameTickBit_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) (w : FrameWire n r) :
    (frameTickBit prev W A choice w).eval x 0 = (f.tick t (choice.eval x 0)).encode w := by
  cases hctrl : f.control with
  | inl o =>
    cases o <;> cases hb : choice.eval x 0 <;>
      simp [frameTickBit, hp, Frame.encode, hctrl, haltBit, Frame.tick, hb]
  | inr q =>
    obtain ⟨hq, hqa⟩ := hw q hctrl
    let q' : Fin (n+1) := ⟨q,hq⟩
    let u := f.cells none (Cell.center (r+1))
    let v := fun j => f.cells (some j) (Cell.center (r+1))
    have key := firstRow_action t q' u v
    change (f.lookup t q).map Rule.action = _ at key
    have hn (o : Output) : (prev (.inl (.inl o))).eval x 0 = false := by
      rw [hp]
      simp [Frame.encode, hctrl]
    simp only [frameTickBit, eval_mux, hn, Bool.false_eq_true, ite_false, Frame.tick, hctrl, key]
    rw [lookupBitNet_eval _ _ _ _ t q' u v hqa]
    cases firstRow t q' u v with
    | none => simp only [Option.map_none, Option.getD_none, Frame.applyAction]
    | some j =>
      simp only [Option.map_some, Option.getD_some]
      exact rowBit_eval prev W A choice x t f ha hp hqa.tape j w

/-- Bitwise correctness for all three symbol codes, every state code and every
halting result of the complete successor row. -/
theorem frameStepNet_eval (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) (w : FrameWire n r) :
    (frameStepNet prev W A choice).eval x ((Fintype.equivFin (FrameWire n r)) w) =
      (f.tick t (choice.eval x 0)).encode w := by
  rw [frameStepNet, framePack_eval]
  exact frameTickBit_eval prev W A choice x t f ha hp hw w

/-- Vector form for composing successive rows of the tableau. -/
theorem frameStepNet_eval_encodeBits (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1)
    (x : Fin a → Bool) (t : Table n) (f : Frame n (r+1))
    (ha : A.Agrees x t) (hp : ∀ w, (prev w).eval x 0 = f.encode w)
    (hw : f.lookupAgrees t x W) :
    (frameStepNet prev W A choice).eval x = (f.tick t (choice.eval x 0)).encodeBits := by
  funext i
  obtain ⟨w, rfl⟩ := (Fintype.equivFin _).surjective i
  rw [Frame.encodeBits_wire]
  exact frameStepNet_eval prev W A choice x t f ha hp hw w

private theorem moveBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (j : Fin n) (p : Bool) (w : FrameWire n r) :
    (moveBit prev W A j p w).net.count ≤ 24*(C+1) := by
  rcases w with (o | state) | ⟨tape,i,s⟩
  · simp only [moveBit, count_constant]; omega
  · exact (ha.state j p state).trans (by omega)
  · exact count_cellUpdateNet (fun t k s => prev (.inr (t,k,s)))
      (A.inputMove j p) (A.workMove j p) (A.workWrite j p) W.tapeActive C
      (fun t k s => hp (.inr (t,k,s))) (ha.inputMove j p) (ha.workMove j p)
      (ha.workWrite j p) hw.tape tape i s

private theorem rowBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) (j : Fin n) (w : FrameWire n r) :
    (rowBit prev W A choice j w).net.count ≤ 160*(C+1) := by
  have h0 := moveBit_count prev W A hp hw ha j false w
  have h1 := moveBit_count prev W A hp hw ha j true w
  have hk0 := ha.kind j 0
  have hk1 := ha.kind j 1
  have ho0 := ha.out j .zero
  have hop := ha.out j .pos
  simp only [rowBit, count_mux, haltBit, count_constant]
  omega

/-- Explicit gate cost per output bit, including priority search over the table. -/
def frameTickBitBudget (n C : ℕ) : ℕ := lookupBitBudget n C (160*(C+1)) + 60*(C+1)

theorem frameTickBit_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) (w : FrameWire n r) :
    (frameTickBit prev W A choice w).net.count ≤ frameTickBitBudget n C := by
  have h := lookupBitNet_count W _ ((Frame.halted n r .zero).encode w) hw
    (fun j => rowBit_count prev W A choice hp hw ha hc j w)
  have h0 := hp (.inl (.inl .zero))
  have hpos := hp (.inl (.inl .pos))
  have hneg := hp (.inl (.inl .neg))
  simp only [frameTickBitBudget, frameTickBit, count_mux, haltBit, count_constant]
  omega

/-- A polynomial number of Boolean gates realizes all the new cells and the
control simultaneously whenever its one-bit input tests have bounded size. -/
theorem frameStepNet_count (prev : FrameWire n (r+1) → BooleanNetwork a 1)
    (W : LookupSignals n a) (A : ActionSignals n a) (choice : BooleanNetwork a 1) {C : ℕ}
    (hp : ∀ w, (prev w).net.count ≤ C) (hw : W.Bounded C) (ha : A.Bounded C)
    (hc : choice.net.count ≤ C) :
    (frameStepNet prev W A choice).net.count ≤
      Fintype.card (FrameWire n r) * frameTickBitBudget n C := by
  apply framePack_count
  exact frameTickBit_count prev W A choice hp hw ha hc

end SignedProgram

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedVerifierBudget
section
/-! # Polynomial resource bounds for the full signed verifier clock -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

/-- On radius `r < n^100`, a per-tick polynomial in `n+r+2` stays polynomial in
`n` after summing the entire clock. This also accounts for guesses, the
initial row, and both occurrences of the final decoder check. -/
theorem verifierBudget_le {n h cost check P a C b : ℕ} (hn : 1 ≤ n)
    (stepCost : Fin (n^100) → ℕ) (hh : h ≤ 100*(n+2)^3)
    (hcheck : check ≤ P*(n+2)^a)
    (hstep : ∀ r, stepCost r ≤ C*(n + r.val + 2)^b)
    (hcost : cost ≤ Fintype.card (FrameWire n (n^100)) +
      (∑ r, stepCost r) + 2*(check+1)) :
    n + (h+n^100) + cost + 1 ≤
      (3000 + C*4^b + 2*P*3^a) * n^(100*(4+a+b)) := by
  let T := n^100
  let D := 100*(4+a+b)
  let Q := n^D
  have comp (k : ℕ) (hk : k ≤ D) : n^k ≤ Q := Nat.pow_le_pow_right hn hk
  have hnT : n ≤ T := by simpa [T] using Nat.pow_le_pow_right hn (show 1 ≤ 100 by decide)
  have hT : 1 ≤ T := hn.trans hnT
  have hQ : 1 ≤ Q := by simpa using comp 0 (Nat.zero_le D)
  have htQ : T ≤ Q := comp 100 (by dsimp [D]; omega)
  have h2Q : T^2 ≤ Q := by
    dsimp only [T]
    rw [← pow_mul]
    exact comp _ (by dsimp [D]; omega)
  have h3Q : n^3 ≤ Q := comp 3 (by dsimp [D]; omega)
  have haQ : n^a ≤ Q := comp a (by dsimp [D]; omega)
  have hbQ : T^(b+1) ≤ Q := by
    dsimp only [T]
    rw [← pow_mul]
    exact comp _ (by dsimp [D]; omega)
  have nsmall : n+2 ≤ 3*n := by omega
  have hguess : h ≤ 2700*Q := calc
    h ≤ 100*(3*n)^3 := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nsmall _))
    _ = 2700*n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3Q
  have hparse : check ≤ P*3^a*Q := calc
    check ≤ P*(3*n)^a := hcheck.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nsmall _))
    _ = P*3^a*n^a := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ haQ
  have hf : Fintype.card (FrameWire n (n^100)) ≤ 23*Q := calc
    _ = 3+(n+1)+(n+1)*((2*T+1)*3) := frameWire_card _ _
    _ ≤ 3+(T+1)+(T+1)*((2*T+1)*3) := by gcongr
    _ ≤ 23*T^2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ h2Q
  have hrs (r : Fin (n^100)) : n+r.val+2 ≤ 4*T := by
    have hr : r.val < T := r.isLt
    omega
  have hs : (∑ r, stepCost r) ≤ C*4^b*Q := calc
    _ ≤ ∑ _ : Fin (n^100), C*(4*T)^b :=
      Finset.sum_le_sum fun r _ => (hstep r).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hrs r) _))
    _ = T * (C*(4*T)^b) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ = C*4^b*T^(b+1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hbQ
  have hnQ := hnT.trans htQ
  change n + (h + T) + cost + 1 ≤ (3000 + C*4^b + 2*P*3^a)*Q
  nlinarith only [hcost, hguess, hparse, hf, hs, hnQ, htQ, hQ]

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end
