-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0177
import OAI.Fused.B0074x0
import OAI.Fused.B0076x4
import OAI.Fused.B0178x2
import OAI.Fused.B0178x0
import OAI.Fused.B0187x0
import OAI.Fused.B0179
import Mathlib.Data.Nat.Log

-- SOURCE OAI.Computability.BorderVNP.TeamPrivateCompiler
section
/-!
# The complete private subroutine on raw binary data

The loader, the signed multitape interpreter and the cleanup controls form one
fixed bit-stack program. Its three terminal labels are reusable caller continuations.
The replay theorem starts from raw bits, preserves every private branch choice and
returns with an empty workspace within a linear bound in the input length and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- The complete private control, with disjoint loader, machine and signed return states. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | run (q : TeamPrivateFragment.Label Q (m*g))
  | result (sign : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

private def launch (start : Q) (bits : Fin (m*g) → Bool) : Control Q m g :=
  .run (.inl (.ready start bits))

/-- A concrete fixed finite-control table for any private symbol-tape routine. -/
noncomputable def code (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (start : Q) : StackCode (TeamPrivateInput.NativePort m g) (Control Q m g)
  | .load q => ((TeamPrivateInput.code (fun b => a.bits (digit b))) q).rename (TeamPrivateInput.ports i)
      (TeamPrivateInput.withHead a digit i Control.load (launch start))
  | .run q => TeamPrivateFragment.rows (trackTable a P) Sum.inr Control.run Control.result q
  | .result sign => .halt sign.isSome

/-- The terminal sign read by the universal signed stack processor. -/
def negative : Control Q m g → Bool
  | .result (some true) => true
  | _ => false

/-- An actual native signed path compiles all the way from a raw input stack to a
signed return label, with its exact list of binary choices consumed. -/
theorem run_input (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code a digit i P start))
      (TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)))
      (Control.load .start, choices ++ suffix) (TeamPrivateInput.initial bs)
      (Control.result sign, suffix) (fun _ => []) := by
  let C := code a digit i P start
  have hload := TeamPrivateInput.native_runs a digit i bs C Control.load (launch start) (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let t := tracks a (input a.blank digit i bs)
  have hbody := TeamPrivateFragment.run_linked run Sum.inr Sum.inr_injective Control.run Control.result C
    (fun _ => rfl) (TeamPrivateInput.loaded a digit i bs) suffix
  have hbank : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (bank t) =
      TeamPrivateInput.loaded a digit i bs := installStacks_eq Sum.inr_injective _ _ (fun _ => rfl)
  have hclear : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (fun _ => []) =
      fun _ => [] := by
    funext k
    cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rw [hbank, hclear] at hbody
  exact (TeamPrivateFragment.replay_segment hload (choices ++ suffix)).trans hbody

/-- The exact elementary time for a compiled accepting path is linear in the binary
input length and native transition count for fixed tape count and alphabet width. -/
theorem run_input_cost_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) :
    TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)) ≤
      (2*g+4)*bs.length + n*(3*(m*g)+2) + 2*(m*g) + 5 := by
  have h := TeamPrivateFragment.run_cost_le run
  have hi := input_cells_le a digit i bs
  have hh : bs.tail.length ≤ bs.length := by simp
  calc
    _ ≤ ((g+4)*bs.length+3) + (n*(3*(m*g)+2) + bs.length*g + 2*(m*g)+2) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 3
      · omega
    _ = _ := by ring

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateValue
section
/-!
# Signed path value of the complete private call

For a private routine whose branches stop within a common native clock, the fixed
stack code, including binary input loading and clearing all private stacks, stops
on every branch and returns exactly the native signed path sum. The single stack
clock is linear in the input size and native time for fixed alphabet and tape count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- All branches, including rejecting ones, reach a native terminal by the given clock. -/
def Stops (P : Table Q d) : ℕ → Q → (Fin d → Track) → Prop
  | 0, _, _ => False
  | f+1, q, t => match P q (heads t) with
    | .halt .. => True
    | .one c => Stops P f c.next (c.apply t)
    | .two l r => Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t)

/-- The ordinary multitape stopping bound for all branches at the native symbol level. -/
def TapeStops (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → Prop
  | 0, _, _ => False
  | f+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt .. => True
    | .one c => TapeStops P blank f c.next (c.apply blank ts)
    | .two l r => TapeStops P blank f l.next (l.apply blank ts) ∧ TapeStops P blank f r.next (r.apply blank ts)

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- The compiler can spend this many elementary stack steps from a ready control, including
terminal cleanup. There are two private bit stacks per track. -/
def budget (f : ℕ) (t : Fin d → Track) : ℕ := f*(3*d+2) + cells t + 2*d + 3

private def ambient (t : Fin d → Track) : Stacks (Bool ⊕ Port d) :=
  Sum.elim (fun _ => []) (bank t)

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

private theorem install_eq (t u : Fin (m*g) → Track) :
    installStacks Sum.inr (ambient t) (bank u) = ambient u := by
  funext k
  cases k with
  | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
  | inr p => exact installStacks_at Sum.inr_injective _ _ _

private theorem sweep (c : Command Q (m*g)) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t)))) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t))))) (ambient (c.apply t)) := by
  have r := (sweep_run (trackTable a P) c t).lift Sum.inr Sum.inr_injective
    (TeamPrivateCompiler.Control.run ∘ Sum.inl) (ambient t) (target := TeamPrivateCompiler.code a digit i P start) (by
      intro q h
      change TeamPrivateFragment.rows (trackTable a P) Sum.inr TeamPrivateCompiler.Control.run TeamPrivateCompiler.Control.result (.inl q) = _
      cases hc : TeamPrivateTape.code (trackTable a P) q <;> simp_all [TeamPrivateFragment.rows])
  simpa only [install_eq, Function.comp_apply] using r

private theorem cleanup (o : Option Bool) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) (ambient t)
      (.result o) (fun _ => []) := by
  have r := TeamPrivateCleanup.all_linked (TeamPrivateCompiler.code a digit i P start) Sum.inr Sum.inr_injective
    (fun z => .run (.inr (o,z))) (.result o) (ambient t) (fun _ => rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

private theorem prepend_run {K R : Type*} [DecidableEq K] {C : StackCode K R} (neg : R → Bool)
    {n q s r u} (run : StackRuns C n q s r u) {fuel : ℕ} (hn : n ≤ fuel) {v : ℤ}
    (hv : StopsWithin C (fuel-n) r u ∧ TeamStack.paths C neg (fuel-n) r u = v) :
    StopsWithin C fuel q s ∧ TeamStack.paths C neg fuel q s = v := by
  obtain ⟨hs, hw⟩ := hv
  have he : fuel - n + n = fuel := Nat.sub_add_cancel hn
  exact ⟨he ▸ (run.stopsWithin_iff _).mpr hs, he ▸ (signedPaths_runs run _).trans hw⟩

/-- At a ready state, all branches stop and the returned path sum is the signed sum of
the multitape transition table. The cost includes the clearing of terminal workspace. -/
theorem ready_value (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (stop : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.run (.inl (.ready q (heads t)))) (ambient t) = paths (trackTable a P) f q t := by
  induction f generalizing q t ticks with
  | zero => exact stop.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have continuation (c : Command Q (m*g)) (hs : Stops (trackTable a P) f c.next (c.apply t)) :
        StopsWithin M ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ∧
          TeamStack.paths M TeamPrivateCompiler.negative ticks (.run (.inl (.sweep c 0 (heads t))))
            (ambient t) = paths (trackTable a P) f c.next (c.apply t) := by
      have hg := cells_apply_le c t
      have hleft : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by
        unfold budget at ht ⊢
        rw [Nat.succ_mul] at ht
        omega
      exact prepend_run _ (sweep a digit i P start c t) (by omega) (ih _ _ hs _ (by omega))
    change StopsWithin M (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths M TeamPrivateCompiler.negative (ticks+1) (.run (.inl (.ready q (heads t))))
        (ambient t) = paths (trackTable a P) (f+1) q t
    cases h : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let o : Option Bool := if accept then some sign else none
      have hrow : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, h, o]
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      apply prepend_run _ (cleanup a digit i P start o t) hfit.le
      obtain ⟨left, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [hl]
      cases accept <;> cases sign <;>
        simp [o, StopsWithin, TeamStack.paths, TeamPrivateCompiler.code,
          TeamPrivateCompiler.negative, TeamTape.haltWeight]
    | one c =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      simpa only [StopsWithin, TeamStack.paths, paths, hrow, h] using continuation c stop
    | two l r =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .choose
          (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      have ⟨sl, vl⟩ := continuation l stop.1
      have ⟨sr, vr⟩ := continuation r stop.2
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      exact ⟨⟨sl, sr⟩, by rw [vl, vr]⟩

/-- On arbitrary binary input the concrete loader, interpreter and cleanup code return
the exact signed path sum of the ordinary finite-alphabet multitape machine. -/
theorem input_value (bs : List Bool) (f : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs)) (ticks : ℕ)
    (ht : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.load .start) (TeamPrivateInput.initial bs) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.load .start) (TeamPrivateInput.initial bs) = tapePaths P a.blank f start (input a.blank digit i bs) := by
  let entry (bits : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start bits))
  have load := TeamPrivateInput.native_runs a digit i bs (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  rw [← track_paths]
  apply prepend_run _ load (by omega)
  exact ready_value a digit i P start _ _ _ ((track_stops_iff ..).mpr stop) _ (by omega)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateClock
section
/-! # The processor clock for compiled private tape calls

Each private call starts from the bits of its actual read words. Its loader, native steps,
and final cleanup together cost a fixed multiple of the private time bound. Summing these
costs over the calls of one processor and adding the local record operations gives the
elementary time used by the two-tape compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateClock

open Filter TeamPrivateTape
open VPVNP.BurstRAM (Word)

variable {Q Γ : Type} {m g w n k : ℕ}

/-- One native path on the fixed-width words read by the team RAM. The table and its
entry may vary between calls on the same processor. -/
structure Path (Q Γ : Type) (m g w : ℕ) where
  /-- Native alphabet and its fixed bit-plane width. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each supplied binary digit. -/
  digit : Bool → Γ
  /-- Tape receiving the word interval. -/
  inputTape : Fin m
  /-- The private machine selected at this call. -/
  table : TapeTable Q Γ m
  /-- Entry state of the native call. -/
  start : Q
  /-- Words read from the burst interval in increasing address order. -/
  words : List (Word w)
  /-- Number of continuing native transitions on this path. -/
  time : ℕ
  /-- Choices taken at native nondeterministic branches. -/
  choices : List Bool
  /-- Signed terminal result. -/
  sign : Option Bool
  /-- The occupied tape cells at return, before cleanup. -/
  finalTapes : Fin (m*g) → Track
  /-- The actual path of the machine starting from these read words. -/
  run : TeamPrivateFragment.Run (trackTable alphabet table) time start
    (tracks alphabet (input alphabet.blank digit inputTape (TeamPrivateCall.inputBits words)))
    choices sign finalTapes

/-- Exact stack instructions in the compiled replay from raw input to clean signed return. -/
def Path.cost (p : Path Q Γ m g w) : ℕ :=
  TeamPrivateInput.steps g (TeamPrivateCall.inputBits p.words) +
    (p.time * (2*(m*g)+2) + 1 + TeamPrivateCleanup.steps (bank p.finalTapes))

/-- Machine-dependent constant for a private call, uniform in the binary input and clock. -/
def coefficient (m g : ℕ) : ℕ := (2*g+4) + (3*(m*g)+2) + (2*(m*g)+5)

/-- The cost counts an actual deterministic replay of the original branch choices. -/
theorem Path.replay (p : Path Q Γ m g w) (suffix : List Bool) :
    VPVNP.RAMTape.StackRuns (TeamPrivateFragment.replay
      (TeamPrivateCompiler.code p.alphabet p.digit p.inputTape p.table p.start)) p.cost
      (.load .start, p.choices ++ suffix) (TeamPrivateInput.initial (TeamPrivateCall.inputBits p.words))
      (.result p.sign, suffix) (fun _ => []) :=
  TeamPrivateCompiler.run_input p.alphabet p.digit p.inputTape p.table p.start _ p.run suffix

/-- A private call reading at most the rounded square-root burst of words and running
for at most the native time bound fits a fixed multiple of that bound in stack instructions. -/
theorem Path.cost_le (p : Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hq : p.words.length ≤ TeamScales.width n (1/2)) (ht : p.time ≤ n^25) :
    p.cost ≤ coefficient m g * n^25 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hwidth : TeamScales.width n (1/2) ≤ n := by
    have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2 : ℝ) ≤ 1))
    simpa only [TeamScales.width, Real.rpow_one, Nat.floor_natCast] using h
  have hlen : (TeamPrivateCall.inputBits p.words).length ≤ n^25 := by
    rw [TeamPrivateCall.inputBits_length]
    calc
      _ ≤ n*n := Nat.mul_le_mul (hq.trans hwidth) hw
      _ = n^2 := (sq n).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  have hc := TeamPrivateCompiler.run_input_cost_le p.alphabet p.digit p.inputTape p.table p.start _ p.run
  have h1 : 1 ≤ n^25 := one_le_pow₀ hn
  calc
    _ ≤ (2*g+4)*(TeamPrivateCall.inputBits p.words).length + p.time*(3*(m*g)+2) + 2*(m*g)+5 := hc
    _ ≤ (2*g+4)*n^25 + n^25*(3*(m*g)+2) + (2*(m*g)+5)*n^25 := by
      have hconst := Nat.mul_le_mul_left (2*(m*g)+5) h1
      have hinput := Nat.mul_le_mul_left (2*g+4) hlen
      have htime := Nat.mul_le_mul_right (3*(m*g)+2) ht
      omega
    _ = _ := by unfold coefficient; ring

/-- The sum of the exact private-path costs of a processor with at most one call per
local step is bounded by a fixed multiple of the twenty-sixth power of its length. -/
theorem private_sum_le (paths : Fin k → Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hk : k ≤ n) (hq : ∀ j, (paths j).words.length ≤ TeamScales.width n (1/2))
    (ht : ∀ j, (paths j).time ≤ n^25) :
    ∑ j, (paths j).cost ≤ coefficient m g * n^26 := by
  calc
    _ ≤ ∑ _ : Fin k, coefficient m g * n^25 := Finset.sum_le_sum fun j _ =>
      (paths j).cost_le hn hw (hq j) (ht j)
    _ = k * (coefficient m g * n^25) := by simp
    _ ≤ n * (coefficient m g * n^25) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

/-- Uniform physical clock for all processors of a fixed tape count and alphabet width.
The additional local work consists of at most a quadratic number of operations, each
using at most a fixed multiple of the fourth power of the processor length. -/
theorem eventually_processor_clock (m g ports c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w k records : ℕ} (paths : Fin k → Path Q Γ m g w)
      (other : Fin records → ℕ), w ≤ n → k ≤ n →
      (∀ j, (paths j).words.length ≤ TeamScales.width n (1/2)) →
      (∀ j, (paths j).time ≤ n^25) → records ≤ n^2 → (∀ j, other j ≤ c*n^4) →
      let T := (∑ j, (paths j).cost) + ∑ j, other j
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop 1, TeamStack.eventually_physical_clock
    (max (coefficient m g) c) ports] with n hn clock
  intro w k records paths other hw hk hq ht hr ho
  have hprivate := private_sum_le paths hn hw hk hq ht
  have hother : ∑ j, other j ≤ n^2*(c*n^4) := calc
    _ ≤ ∑ _ : Fin records, c*n^4 := Finset.sum_le_sum fun j _ => ho j
    _ = records*(c*n^4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  apply clock
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · exact hprivate.trans (by
      rw [← Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (le_max_left ..))
  · exact hother.trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (le_max_right ..))

end TeamPrivateClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteChoices
section
/-! # Choice prefixes for complete physical processor paths

The source RAM and the validator take binary choices at different clock ticks. An
infinite supply of bits lets both machines consume exactly their own finite prefix.
A bounded private machine determines that prefix on every supply, including the
branches whose contribution is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- An unlimited branch supply. Only a finite prefix contributes to a path. -/
abbrev Supply := ℕ → Bool

/-- First `n` choices, in consumption order. -/
def takeBits (s : Supply) (n : ℕ) := List.ofFn fun i : Fin n => s i.val

/-- Supply left to the continuation after a finite segment. -/
def drop (s : Supply) (n : ℕ) : Supply := fun i => s (n+i)

@[simp] theorem prefix_zero (s : Supply) : takeBits s 0 = [] := rfl

@[simp] theorem prefix_length (s : Supply) (n : ℕ) : (takeBits s n).length = n := List.length_ofFn

/-- Consume the first bit before running a continuation on the remaining stream. -/
theorem prefix_succ (s : Supply) (n : ℕ) : takeBits s (n+1) = s 0 :: takeBits (drop s 1) n := by
  rw [takeBits, List.ofFn_succ]
  congr 1
  simp only [takeBits, drop, Fin.val_succ, Nat.add_comm]

@[simp] theorem drop_zero (s : Supply) : drop s 0 = s := by funext i; simp [drop]

/-- Successive shifts of the choice stream add their offsets. -/
theorem drop_drop (s : Supply) (a b : ℕ) : drop (drop s a) b = drop s (a+b) := by
  funext i; simp only [drop, Nat.add_assoc]

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

/-- All bounded private tape paths, including rejecting halts, arise with their exact
finite choice prefix from an arbitrary supplied stream. -/
theorem private_prefix {P : Table Q d} {f q t} (halt : Stops P f q t) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < f ∧ ∃ out u, Run P n q t (takeBits s a) out u := by
  induction f generalizing q t s with
  | zero => exact False.elim halt
  | succ f ih =>
    cases h : P q (heads t) with
    | halt accept neg =>
      exact ⟨0, 0, le_rfl, Nat.zero_lt_succ _, _, _, .stop h⟩
    | one c =>
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih (q := c.next) (t := c.apply t) (by simpa [Stops, h] using halt) s
      exact ⟨a, n+1, by omega, by omega, out, u, .one h run⟩
    | two l r =>
      let b := s 0
      let c := if b then r else l
      have both : Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t) := by simpa [Stops, h] using halt
      have hs : Stops P f c.next (c.apply t) := by cases hb : b <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte]; exacts [both.1, both.2]
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih hs (drop s 1)
      exact ⟨a+1, n+1, by omega, by omega, out, u, prefix_succ s a ▸ Run.two b h run⟩

/-- Extend any finite replay witness to a supply without changing its consumed bits. -/
def extend (bs : List Bool) : Supply := fun i => bs[i]?.getD false

/-- Reading the full original prefix from its extension returns exactly that witness. -/
theorem prefix_extend (bs : List Bool) : takeBits (extend bs) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [takeBits, extend]

end TeamSiteChoices

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateTimeout
section
/-! # A fixed native timer for every private branch

One extra two-sided tape stores a unary budget. Each continuing native
transition consumes one mark in parallel with the original tape moves. At
the boundary an original halt keeps its sign and an attempted continuation
returns zero. The table is independent of the budget and of all private data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue
open scoped Classical

variable {Q Γ : Type} {m : ℕ} (blank mark : Γ)

/-- Initial timer with its next mark under the head. The left stack records
visited positions and can have any contents. -/
def meter (left : List Γ) : ℕ → SymbolTape Γ
  | 0 => ⟨left,blank,[]⟩
  | n+1 => ⟨left,mark,List.replicate n mark⟩

/-- Add the separate clock tape to an arbitrary native configuration. -/
def timedTapes (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) : Fin (m+1) → SymbolTape Γ :=
  Fin.cons (meter blank mark left n) ts

/-- Consume one clock mark in the very step that applies the old command. -/
def command (c : TapeCommand Q Γ m) : TapeCommand Q Γ (m+1) :=
  ⟨c.next, Fin.cons blank c.write, Fin.cons (some true) c.direction⟩

private theorem command_next (c : TapeCommand Q Γ m) : (command blank c).next = c.next := rfl

private theorem step_meter (left : List Γ) (n : ℕ) :
    (meter blank mark left (n+1)).move blank blank (some true) =
      meter blank mark (blank :: left) n := by
  cases n <;> simp [meter,SymbolTape.move,List.replicate_succ]

/-- Simultaneous tape motion consumes exactly one mark and performs exactly
the prescribed operation on every original tape. -/
theorem command_apply (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) (c : TapeCommand Q Γ m) :
    (command blank c).apply blank (timedTapes blank mark left (n+1) ts) =
      timedTapes blank mark (blank :: left) n (c.apply blank ts) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [command,TapeCommand.apply,timedTapes] using step_meter blank mark left n
  · simp [command,TapeCommand.apply,timedTapes]

/-- Fixed finite native table. A halted computation can use its last clock
check even when all marks have been consumed. -/
noncomputable def table (P : TapeTable Q Γ m) : TapeTable Q Γ (m+1) := fun q h =>
  match P q (fun i => h i.succ) with
  | .halt a s => .halt a s
  | .one c => if h 0 = mark then .one (command blank c) else .halt false false
  | .two l r => if h 0 = mark then .two (command blank l) (command blank r) else .halt false false

variable (P : TapeTable Q Γ m) (hmark : blank ≠ mark)

private theorem old_heads (left : List Γ) (n : ℕ) (ts : Fin m → SymbolTape Γ) :
    (fun i => (timedTapes blank mark left n ts i.succ).head) = fun i => (ts i).head := by
  funext i
  simp [timedTapes]

include hmark in
/-- Uniform timeout on every branch, including malformed contents of the
original tapes and arbitrarily chosen fresh branch bits. -/
theorem stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    TapeStops (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [TapeStops,table,h,timedTapes,meter,hmark]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [table,old_heads,h]
    | one c =>
      simpa only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
        using (show TapeStops (table blank mark P) blank (n+1) c.next
          (timedTapes blank mark (blank::left) n (c.apply blank ts)) from
          ih c.next (blank::left) (c.apply blank ts))
    | two l r =>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next]
      exact ⟨ih l.next (blank::left) (l.apply blank ts),ih r.next (blank::left) (r.apply blank ts)⟩

include hmark in
/-- A clocked table implements exactly the original truncated integer signed
path sum on any supplied data. A timeout contributes zero. -/
theorem value (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ) :
    tapePaths (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) =
      tapePaths P blank (n+1) q ts := by
  induction n generalizing q left ts with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      simp [tapePaths,table,h,timedTapes,meter,hmark,TeamTape.haltWeight]
  | succ n ih =>
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [tapePaths.eq_2,tapePaths.eq_2]
    cases h : P q (fun i => (ts i).head) <;>
      simp only [table,old_heads,h,hm,↓reduceIte,command_apply,command_next,ih]

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateTimeoutReplay
section
/-! # Exact branch choices of the native timeout

The timer uses no choice bits. On bounded data it preserves each separate
signed or zero return and the exact spelling of the private path. On other
data its extra terminal represents a zero at the clock boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateTimeout

open TeamPrivateTape TeamPrivateValue TeamPrivateCall
open scoped Classical

variable {Q Γ : Type} {m g : ℕ}

/-- Replay on symbol tapes, retaining the precise sign (including zero) and
rejecting a noncanonical surplus or shortage of private choice bits. -/
def symbolEval (P : TapeTable Q Γ m) (blank : Γ) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option (Option Bool)
  | 0, _, _, _ => none
  | f+1, q, ts, bits =>
    match P q (fun i => (ts i).head) with
    | .halt a s => if bits = [] then some (if a then some s else none) else none
    | .one c => symbolEval P blank f c.next (c.apply blank ts) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l
                     symbolEval P blank f c.next (c.apply blank ts) tail

/-- The bit-track interpreter and the symbol interpreter recognize exactly
the same path spellings and signed returns. -/
theorem symbolEval_tracks (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ)
    (q : Q) (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (evaluate (trackTable a P) f q (tracks a ts) bits).map Prod.fst = symbolEval P a.blank f q ts bits := by
  induction f generalizing q ts bits with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        fun i => (ts i).head := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    rw [evaluate,symbolEval]
    unfold trackTable
    rw [he]
    cases h : P q (fun i => (ts i).head) with
    | halt accept sign => by_cases hb : bits = [] <;> simp [hb]
    | one c =>
      change (evaluate (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) bits).map Prod.fst = _
      rw [tracks_apply,ih]
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b tail =>
        cases b with
        | false =>
          change (evaluate (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f l.next (l.apply a.blank ts) tail
          rw [tracks_apply,ih]
        | true =>
          change (evaluate (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) tail).map Prod.fst =
            symbolEval P a.blank f r.next (r.apply a.blank ts) tail
          rw [tracks_apply,ih]

variable (blank mark : Γ) (P : TapeTable Q Γ m)

/-- No timeout occurs along a bounded original call. All zero returns, signed
returns and exact private bit strings coincide path by path. -/
theorem symbolEval_at_stops (n : ℕ) (q : Q) (left : List Γ) (ts : Fin m → SymbolTape Γ)
    (bits : List Bool) (bounded : TapeStops P blank (n+1) q ts) :
    symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits =
      symbolEval P blank (n+1) q ts bits := by
  induction n generalizing q left ts bits with
  | zero =>
    rw [TapeStops] at bounded
    cases h : P q (fun i => (ts i).head) with
    | halt a s => simp [symbolEval,table,timedTapes,h]
    | one c => simp [h,TapeStops] at bounded
    | two l r => simp [h,TapeStops] at bounded
  | succ n ih =>
    have head_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
        fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [TapeStops] at bounded
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,head_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [h] at bounded
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits bounded
    | two l r =>
      simp only [h] at bounded
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs bounded.1
        · exact ih r.next _ _ bs bounded.2

/-- Even on malformed inputs, the finite timer introduces no new positive
or negative returns. A newly reached timeout returns zero. -/
theorem symbolEval_signed (hmark : blank ≠ mark) (n : ℕ) (q : Q) (left : List Γ)
    (ts : Fin m → SymbolTape Γ) (bits : List Bool) :
    (symbolEval (table blank mark P) blank (n+1) q (timedTapes blank mark left n ts) bits).join =
      (symbolEval P blank (n+1) q ts bits).join := by
  induction n generalizing q left ts bits with
  | zero =>
    cases h : P q (fun i => (ts i).head) <;>
      cases bits <;> simp [symbolEval,table,timedTapes,meter,h,hmark]
  | succ n ih =>
    have heads_eq : (fun i => (timedTapes blank mark left (n+1) ts i.succ).head) =
      fun i => (ts i).head := by funext i; simp [timedTapes]
    have hm : (timedTapes blank mark left (n+1) ts 0).head = mark := by simp [timedTapes,meter]
    rw [symbolEval.eq_2,symbolEval.eq_2]
    simp only [table,heads_eq,hm]
    cases h : P q (fun i => (ts i).head) with
    | halt a s => rfl
    | one c =>
      simp only [↓reduceIte,command_apply]
      exact ih c.next _ _ bits
    | two l r =>
      cases bits with
      | nil => rfl
      | cons b bs =>
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte,command_apply]
        · exact ih l.next _ _ bs
        · exact ih r.next _ _ bs

end TeamPrivateTimeout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellStackTape
section
/-! # Calling a named-stack cell validator as a private multitape routine

The head of each tape scans the top of one named stack. A blank terminates that stack.
Push moves to the left, then writes. Pop erases the scanned digit and moves right.
Each instruction takes two native steps, with just one binary choice for a guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.StackTape

open VPVNP.RAMTape TeamPrivateTape TeamPrivateValue

variable {K Q : Type} {m : ℕ} [DecidableEq K]

/-- Read the occupied portion of a stack tape, stopping at its first blank. -/
def digits : List (Option Bool) → List Bool
  | [] | none :: _ => []
  | some b :: xs => b :: digits xs

/-- Abstract stack bank seen at an instruction boundary. -/
def values (e : K ≃ Fin m) (t : Fin m → SymbolTape (Option Bool)) : Stacks K :=
  fun k => digits ((t (e k)).head :: (t (e k)).right)

/-- Two native transitions per continuing stack instruction. -/
inductive Control (Q : Type) (m : ℕ) where
  | ready (q : Q)
  | idle (q : Q)
  | write (i : Fin m) (bit : Bool) (q : Q)
  deriving Fintype

private abbrev Head (m : ℕ) := Fin m → Option Bool
private abbrev Tapes (m : ℕ) := Fin m → SymbolTape (Option Bool)

private def stay (q : Control Q m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨q, h, fun _ => none⟩

private def seek (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.write i b q, h, Function.update (fun _ => none) i (some false)⟩

private def write (q : Q) (i : Fin m) (b : Bool) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.ready q, Function.update h i (some b), fun _ => none⟩

private def pop (f : Option Bool → Q) (i : Fin m) (h : Head m) : TapeCommand (Control Q m) (Option Bool) m :=
  ⟨.idle (f (h i)), Function.update h i none, Function.update (fun _ => none) i ((h i).map fun _ => true)⟩

/-- A fixed native private tape table for any signed validator on finitely many named stacks. -/
def table (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool) :
    TapeTable (Control Q m) (Option Bool) m
  | .idle q, h => .one (stay (.ready q) h)
  | .write i b q, h => .one (write q i b h)
  | .ready q, h => match program q with
    | .halt ok => .halt ok (neg q)
    | .goto q' => .one (stay (.idle q') h)
    | .choose l r => .two (stay (.idle l) h) (stay (.idle r) h)
    | .push k b q' => .one (seek q' (e k) b h)
    | .pop k f => .one (pop f (e k) h)

private def head (t : Tapes m) : Head m := fun i => (t i).head

private theorem stay_eq (t : Tapes m) (q : Control Q m) :
    (stay q (head t)).apply none t = t := by funext i; rfl

private theorem push_eq (e : K ≃ Fin m) (k : K) (b : Bool) (q : Q) (t : Tapes m) :
    let u := (seek q (e k) b (head t)).apply none t
    values e ((write q (e k) b (head u)).apply none u) =
      Function.update (values e t) k (b :: values e t k) := by
  dsimp only
  funext j
  by_cases hj : j = k
  · subst j
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, seek, write, TapeCommand.apply, head, SymbolTape.move, hj, hn]

private theorem tail_digits (xs : List (Option Bool)) :
    digits (xs.head?.getD none :: xs.tail) = digits xs := by
  cases xs <;> rfl

private theorem pop_eq (e : K ≃ Fin m) (k : K) (f : Option Bool → Q) (t : Tapes m) :
    values e ((pop f (e k) (head t)).apply none t) =
      Function.update (values e t) k (values e t k).tail := by
  funext j
  by_cases hj : j = k
  · subst j
    cases h : (t (e k)).head <;>
      simp [values, pop, TapeCommand.apply, head, SymbolTape.move, digits, h, tail_digits]
  · have hn : e j ≠ e k := fun he => hj (e.injective he)
    simp [values, pop, TapeCommand.apply, head, SymbolTape.move, hj, hn]

omit [DecidableEq K] in
private theorem head_eq (e : K ≃ Fin m) (k : K) (t : Tapes m) :
    (values e t k).head? = (t (e k)).head := by cases h : (t (e k)).head <;> simp [values, h, digits]

/-- At twice the stack clock the native machine has precisely the same signed count and
stops on every branch exactly when the stack machine does. -/
theorem simulation (e : K ≃ Fin m) (program : StackCode K Q) (neg : Q → Bool)
    (fuel : ℕ) (q : Q) (t : Tapes m) :
    (TapeStops (table e program neg) none (2*fuel) (.ready q) t ↔
      StopsWithin program fuel q (values e t)) ∧
    tapePaths (table e program neg) none (2*fuel) (.ready q) t =
      TeamStack.paths program neg fuel q (values e t) := by
  induction fuel generalizing q t with
  | zero => exact ⟨Iff.rfl,rfl⟩
  | succ fuel ih =>
    rw [Nat.mul_succ]
    cases h : program q with
    | halt ok => simp [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h]
    | goto r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ih r t
    | choose l r =>
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, stay]
      exact ⟨and_congr (ih l t).1 (ih r t).1, congrArg₂ (· + ·) (ih l t).2 (ih r t).2⟩
    | pop k f =>
      let u := (pop f (e k) (head t)).apply none t
      have hp := ih (f (head t (e k))) u
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, pop, stay]
      rw [← pop_eq e k f t, head_eq]
      exact hp
    | push k b r =>
      let u := (seek r (e k) b (head t)).apply none t
      have hp := ih r ((write r (e k) b (head u)).apply none u)
      simp only [TapeStops, StopsWithin, tapePaths, TeamStack.paths, table, h, seek, write]
      rw [← push_eq e k b r t]
      exact hp

private theorem digits_map (xs : List Bool) : digits (xs.map some) = xs := by
  induction xs with | nil => rfl | cons b xs ih => simp [digits, ih]

/-- Loading the ordinary private input tape places exactly the incoming bit string on its
named port, with all the other stacks empty. -/
theorem values_input (e : K ≃ Fin m) (i : K) (xs : List Bool) :
    values e (input none some (e i) xs) = Function.update (fun _ => []) i xs := by
  funext k
  by_cases h : k = i
  · subst k
    cases xs with
    | nil => simp [values, input, digits]
    | cons b xs => simp [values, input, digits, digits_map]
  · have he : e k ≠ e i := fun eq => h (e.injective eq)
    simp [values, input, h, he, digits]

end CellMacro.StackTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellFieldDecoder
section
/-! # Reading binary integers from sparse private descriptors

A field is self-delimiting and most-significant digit first. The two stack sweeps double the
current unary magnitude, then add the new digit. Unary scan offsets occur only on the private
tapes. The routine retains the unconsumed descriptor suffix verbatim.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.FieldDecoder

open VPVNP.RAMTape

/-- Self-delimiting binary digits; a zero tag ends the field. -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Accumulated magnitude while reading a big-endian field. -/
def magnitude : ℕ → List Bool → ℕ
  | a, [] => a
  | a, b :: bs => magnitude (2*a + b.toNat) bs

/-- Data stack, running unary integer, and doubling scratch. -/
inductive Port where
  | input | count | scratch
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Private parser labels. No input-dependent natural number is carried in the control. -/
inductive Phase where
  | tag | digit | double (b : Bool) | first (b : Bool) | second (b : Bool)
  | restore (b : Bool) | put (b : Bool) | low (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Complete finite stack table of the field reader. -/
def code : StackCode Port Phase
  | .tag => .pop .input fun b => b.elim .reject fun present => if present then .digit else .done
  | .digit => .pop .input fun b => b.elim .reject Phase.double
  | .double b => .pop .count fun v => if v.isSome then .first b else .restore b
  | .first b => .push .scratch true (.second b)
  | .second b => .push .scratch true (.double b)
  | .restore b => .pop .scratch fun v => if v.isSome then .put b else .low b
  | .put b => .push .count true (.restore b)
  | .low b => if b then .push .count true .tag else .goto .tag
  | .done => .halt true
  | .reject => .halt false

/-- Bank at a sweep boundary, with both integer stacks in unary. -/
def bank (bits : List Bool) (count scratch : ℕ) : Stacks Port
  | .input => bits
  | .count => List.replicate count true
  | .scratch => List.replicate scratch true

private theorem pop_input (bits bits' : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .input bits' = bank bits' a s := by
  funext k; cases k <;> simp [bank]

private theorem pop_count (bits : List Bool) (a s a' : ℕ) :
    Function.update (bank bits a s) .count (List.replicate a' true) = bank bits a' s := by
  funext k; cases k <;> simp [bank]

private theorem pop_scratch (bits : List Bool) (a s s' : ℕ) :
    Function.update (bank bits a s) .scratch (List.replicate s' true) = bank bits a s' := by
  funext k; cases k <;> simp [bank]

private theorem push_count (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .count (true :: List.replicate a true) = bank bits (a+1) s := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

private theorem push_scratch (bits : List Bool) (a s : ℕ) :
    Function.update (bank bits a s) .scratch (true :: List.replicate s true) = bank bits a (s+1) := by
  funext k; cases k <;> simp [bank, List.replicate_succ]

local macro "decoder_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_
         | refine StackRuns.cons (.goto rfl) ?_)
  <;> try simp only [bank, List.head?_cons, List.tail_cons, List.tail_replicate, pop_count, pop_scratch,
    push_count, push_scratch, pop_input, List.head?_nil, Option.elim_some, Option.elim_none,
    List.head?_replicate, Nat.succ_ne_zero, dite_false, ite_true, ite_false, ↓reduceIte,
    Option.isSome_some, Option.isSome_none, Bool.false_eq_true, Nat.add_one_sub_one])

private theorem double_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (3*a+1) (.double b) (bank bits a s)
      (.restore b) (bank bits 0 (2*a+s)) := by
  induction a generalizing s with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ a ih =>
    rw [Nat.mul_succ, show 3*a+3+1 = (3*a+1)+1+1+1 by omega, Nat.mul_succ]
    decoder_step
    decoder_step
    decoder_step
    rw [show 2*a+2+s = 2*a+(s+1+1) by omega]; exact ih _

private theorem restore_run (bits : List Bool) (b : Bool) (a s : ℕ) :
    StackRuns code (2*s+1) (.restore b) (bank bits a s) (.low b) (bank bits (s+a) 0) := by
  induction s generalizing a with
  | zero =>
    simp only [mul_zero, zero_add]
    decoder_step
    exact .nil ..
  | succ s ih =>
    rw [Nat.mul_succ, show 2*s+2+1 = (2*s+1)+1+1 by omega]
    decoder_step
    decoder_step
    rw [show s+1+a = s+(a+1) by omega]; exact ih _

/-- Exact number of elementary steps for all the binary digits and the terminator. -/
def steps : ℕ → List Bool → ℕ
  | _, [] => 1
  | a, b :: bs => 7*a + 5 + steps (2*a + b.toNat) bs

/-- The finite-control parser expands the compact binary field privately and preserves
the following fields, including for a zero-length digit string and leading zeroes. -/
theorem run (bs suffix : List Bool) (a : ℕ) :
    StackRuns code (steps a bs) .tag (bank (frame bs ++ suffix) a 0) .done
      (bank suffix (magnitude a bs) 0) := by
  induction bs generalizing a with
  | nil =>
    simp only [frame, steps, magnitude, List.cons_append, List.nil_append]
    decoder_step
    exact .nil ..
  | cons b bs ih =>
    let s := frame bs ++ suffix
    have d := double_run s b a 0
    rw [Nat.add_zero] at d
    have r := restore_run s b 0 (2*a)
    rw [Nat.add_zero] at r
    have lo : StackRuns code 1 (.low b) (bank s (2*a) 0) .tag (bank s (2*a+b.toNat) 0) := by
      cases b <;> decoder_step <;> exact .nil ..
    have next := (((d.trans r).trans lo).trans (ih (2*a+b.toNat)))
    rw [steps, show 7*a+5+steps (2*a+b.toNat) bs =
      ((3*a+1 + (2*(2*a)+1) + 1) + steps (2*a+b.toNat) bs)+1+1 by omega]
    simp only [frame, List.cons_append, magnitude]
    decoder_step
    decoder_step
    exact next

private theorem magnitude_ge (a : ℕ) (bs : List Bool) : a ≤ magnitude a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact le_trans (by omega : a ≤ 2*a+b.toNat) (ih _)

/-- The tape cost is linear in the number of digits times the magnitude actually used.
This permits small local offsets to be supplied in a common padded word format. -/
theorem steps_le (a : ℕ) (bs : List Bool) :
    steps a bs ≤ (7*magnitude a bs+5)*bs.length+1 := by
  induction bs generalizing a with
  | nil => simp [steps, magnitude]
  | cons b bs ih =>
    have hg := magnitude_ge (2*a+b.toNat) bs
    have hr := ih (2*a+b.toNat)
    simp only [steps, magnitude, List.length_cons, Nat.mul_succ]
    omega

end CellMacro.FieldDecoder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactOutcomes
section
/-!
# Exact finite outcomes of a clocked private tape call

Each terminating choice sequence occurs once, including a rejecting halt with
weight zero. The two slots of a binary instruction have different first bits
even when they run the same command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

private def prepend (b : Bool) :
    (List Bool × TeamRAM.Sign) ↪ List Bool × TeamRAM.Sign where
  toFun x := (b :: x.1, x.2)
  inj' := by rintro ⟨xs, s⟩ ⟨ys, t⟩ h; simpa using h

private theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

private theorem mem_prefix (b c : Bool) (xs : List Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) :
    (c :: xs, v) ∈ s.map (prepend b) ↔ b = c ∧ (xs, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨ys, u⟩, hm, he⟩ := Finset.mem_map.mp h
    change (b :: ys, u) = (c :: xs, v) at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (b = c ∧ ys = xs) ∧ u = v := by simpa using he
    exact ⟨rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    exact Finset.mem_map.mpr ⟨(xs, v), hm, rfl⟩

private theorem nil_not_mem_prefix (b : Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) : ([], v) ∉ s.map (prepend b) := by
  intro h
  obtain ⟨⟨xs, u⟩, _, he⟩ := Finset.mem_map.mp h
  change (b :: xs, u) = ([], v) at he
  simp at he

/-- The consumed choice strings and their terminal signs within the native clock. -/
def outcomes (P : Table Q d) : ℕ → Q → (Fin d → Track) → Finset (List Bool × TeamRAM.Sign)
  | 0, _, _ => ∅
  | f + 1, q, t => match P q (heads t) with
    | .halt accept neg => {([], sign (if accept then some neg else none))}
    | .one c => outcomes P f c.next (c.apply t)
    | .two l r => (outcomes P f l.next (l.apply t)).map (prepend false) ∪
        (outcomes P f r.next (r.apply t)).map (prepend true)

/-- A choice string and sign occur precisely when replay consumes that string and
returns the indicated sign. -/
theorem mem_outcomes_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (bits : List Bool) (v : TeamRAM.Sign) :
    (bits, v) ∈ outcomes P fuel q t ↔
      (evaluate P fuel q t bits).map (fun x => sign x.1) = some v := by
  induction fuel generalizing q t bits with
  | zero => simp [outcomes, evaluate]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s => cases bits <;> simp [outcomes, evaluate, op, eq_comm]
    | one c => simpa [outcomes, evaluate, op] using ih c.next (c.apply t) bits
    | two l r =>
      cases bits with
      | nil =>
        simp only [outcomes, evaluate, op, Finset.mem_union, nil_not_mem_prefix]
        simp
      | cons b bits =>
        simp only [outcomes, evaluate, op, Finset.mem_union, mem_prefix]
        cases b <;> simp [ih]

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamLink
section
/-! # Installing deterministic and choice-tracked stack fragments in the team validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

/-- A fragment replay can be embedded in a larger nondeterministic machine with precisely
the same consumed choice prefix, including when its normal halt becomes a continuation. -/
theorem replay_lift {src : StackCode K Q} {t q bs s q' rest out}
    (run : StackRuns (replay src) t (q,bs) s (q',rest) out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (rows : ∀ q, (src q).returns = false → target (labels q) = (src q).rename ports labels) :
    StackRuns (replay target) t (labels q,bs) (installStacks ports base s) (labels q',rest) (installStacks ports base out) := by
  let rename (p : Q × List Bool) := (labels p.1, p.2)
  apply run.lift ports hp rename base
  rintro ⟨q, bs⟩ h
  have hc : (src q).returns = false := by
    cases hs : src q <;> first | rfl | simp [replay, hs] at h
  rw [show rename (q,bs) = (labels q,bs) from rfl, replay, rows q hc, replay]
  cases hs : src q <;> simp only [StackOp.rename, Function.comp_def, rename, id_eq]
  cases bs <;> simp; split <;> rfl

end TeamLink

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamGuessReplay
section
/-! # Exact choice-bit consumption of a team word guess

A guessed previous word has one binary spelling. The spelling is consumed by the actual
named-stack rows, with all continuation choices left untouched. Its reverse is the order
in which bits were pushed on the result stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

private theorem set_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext j; cases p <;> cases j <;> rfl

private theorem collect (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w data saved out suffix : List Bool) (len : data.length = w.length) :
    StackRuns (replay target) (4*w.length+1) (labels .scan, data++suffix) (installStacks ports base (bank w saved out))
      (labels .restore, suffix) (installStacks ports base (bank [] (w.reverse++saved) (data.reverse++out))) := by
  induction w generalizing data saved out with
  | nil =>
    have he : data = [] := List.length_eq_zero_iff.mp len
    subst data
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil]
    refine .cons (.pop (k := ports .width) (f := fun b => (labels (b.elim .restore .save), suffix)) ?_) ?_
    · simp [replay, rows .scan (by decide), code, Function.comp_def]
    · simp only [installStacks_at hp, bank, List.head?_nil, List.tail_nil, Option.elim_none, installStacks_update hp, set_bank]
      exact .nil ..
  | cons a w ih =>
    cases data with
    | nil => simp at len
    | cons b data =>
      have step := ih data (a::saved) (b::out) (by simpa using len)
      rw [List.length_cons, show 4*(w.length+1)+1 = ((((4*w.length+1)+1)+1)+1)+1 by omega]
      let rest := data++suffix
      change StackRuns (replay target) _ (labels .scan, b::rest) _ _ _
      refine .cons (.pop (k := ports .width) (f := fun z => (labels (z.elim .restore .save), b::rest)) ?_) ?_
      · simp [replay, rows .scan (by decide), code, Function.comp_def]
      simp only [installStacks_at hp, bank, List.head?_cons, List.tail_cons, Option.elim_some,
        installStacks_update hp, set_bank]
      refine .cons (.push (k := ports .saved) (b := a) (q' := (labels .choose, b::rest)) ?_) ?_
      · simp [replay, rows (.save a) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank]
      refine .cons (.goto (q' := (labels (.write b), rest)) ?_) ?_
      · cases b <;> simp [replay, rows .choose (by decide), code]
      refine .cons (.push (k := ports .out) (b := b) (q' := (labels .scan, rest)) ?_) ?_
      · simp [replay, rows (.write b) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact step

/-- The real choice tape spells the old word in reverse push order. The template word is
restored and exactly those bits are consumed before the caller regains control. -/
theorem replay_runs (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w value suffix : List Bool) (len : value.length = w.length) :
    StackRuns (replay target) (6*w.length+2) (labels .scan, value.reverse++suffix)
      (installStacks ports base (bank w [] [])) (labels .done, suffix)
      (installStacks ports base (bank w [] value)) := by
  have start := collect target ports hp labels base rows w value.reverse [] [] suffix (by simpa using len)
  have restore := (restore_run [] w.reverse value).lift ports hp labels base
    (fun q h => rows q (fun e => by subst q; contradiction))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at start restore
  have h := start.trans (replay_segment restore suffix)
  simpa only [show 4*w.length+1+(2*w.length+1) = 6*w.length+2 by omega] using h

end TeamGuessWord

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionReplayRun
section
/-! # Exact terminal witnesses for a deterministic replay table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape

variable {K Q : Type*} [DecidableEq K]

private theorem step_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (h₁ : StackStep C q s q₁ s₁) (h₂ : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Two replay runs from the same tape contents to actual halting instructions have
identical elapsed time, terminal control (including the unread choice suffix), and stacks. -/
theorem terminal_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂ m n a b}
    (r₁ : StackRuns C m q s q₁ s₁) (r₂ : StackRuns C n q s q₂ s₂)
    (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) : m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  induction r₁ generalizing n with
  | nil =>
    cases r₂ with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons step _ => cases step <;> simp_all
  | cons step _ ih =>
    cases r₂ with
    | nil => cases step <;> simp_all
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step_unique step other
      obtain ⟨he,hl,hs⟩ := ih tail h₁
      exact ⟨congrArg Nat.succ he,hl,hs⟩

/-- Read an accepting terminal label of a deterministic table within its physical clock.
An unresolved choice has no deterministic witness. -/
def observe (C : StackCode K Q) (label : Q → Option Bool) : ℕ → Q → Stacks K → Option Bool
  | 0, _, _ => none
  | n+1, q, s => match C q with
    | .push k b next => observe C label n next (Function.update s k (b :: s k))
    | .pop k f => observe C label n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto next => observe C label n next s
    | .choose .. => none
    | .halt a => if a then label q else none

private theorem observe_runs {C : StackCode K Q} {m q s q' s'} (r : StackRuns C m q s q' s')
    (label : Q → Option Bool) (t : ℕ) : observe C label (t+m) q s = observe C label t q' s' := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [observe]

/-- A nonzero observation requires an actual deterministic run to an accepting halt.
The halt itself consumes one clock tick. -/
theorem observe_iff (C : StackCode K Q) (label : Q → Option Bool) (t : ℕ) (q : Q) (s : Stacks K) (z : Bool) :
    observe C label t q s = some z ↔
      ∃ k < t, ∃ u out, StackRuns C k q s u out ∧ C u = .halt true ∧ label u = some z := by
  constructor
  · induction t generalizing q s with
    | zero => simp [observe]
    | succ t ih =>
      intro h
      have extend {u next} (step : StackStep C q s u next) (val : observe C label t u next = some z) :
          ∃ k < t+1, ∃ v out, StackRuns C k q s v out ∧ C v = .halt true ∧ label v = some z := by
        obtain ⟨k,hk,v,out,run,halt,hlabel⟩ := ih u next val
        exact ⟨k+1,by omega,v,out,.cons step run,halt,hlabel⟩
      cases hc : C q with
      | push i b u => exact extend (.push hc) (by simpa [observe,hc] using h)
      | pop i f => exact extend (.pop hc) (by simpa [observe,hc] using h)
      | goto u => exact extend (.goto hc) (by simpa [observe,hc] using h)
      | choose low high => simp [observe,hc] at h
      | halt a =>
        cases a
        · simp [observe,hc] at h
        · exact ⟨0,Nat.zero_lt_succ _,q,s,.nil ..,hc,by simpa [observe,hc] using h⟩
  · rintro ⟨k,hk,u,out,run,halt,hlabel⟩
    have he : t = (t-(k+1)+1)+k := by omega
    rw [he,observe_runs run,observe,halt]
    exact hlabel

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputLayout
section
/-! # Staging a full processor literal and its routing fields

Both cut lengths fit in `⌈log₂(n+1)⌉` bits at processor length `n`. The parser recovers
the complete prescribed memory segment, including its own program prefix and both length
fields. A following finite table emits exactly two canonical physical slots for each input
bit. Its named-port embedding retains all private parser state and the independent interior
routing bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

/-- Public lengths occupy a fixed compact binary width determined by the processor input length. -/
def digits (n m : ℕ) : List Bool :=
  BurstRAM.wordBits (Fin.ofNat (2^(Nat.clog 2 (n+1))) m)

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

/-- Bit count including both delimiters in the pinned compact length fields. -/
theorem length_parameters (n m i : ℕ) :
    (parameters (digits n m) (digits n i)).length = 4*Nat.clog 2 (n+1)+2 := by
  simp [parameters, digits, Evaluator.InputBank.length_fieldBits]
  omega

/-- The complete length-`n` tape, with a literal of length `t₀`, free residual literal
bits, exterior and pin data, routing input and canonical trailing zeros. -/
theorem run_layout (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    raw.length = n ∧ literal.length = t₀ ∧ ∃ t ≤ 46*n+19,
      program.Runs t (initial raw)
        (loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ padding) data routing) := by
  intro m publicBits literal data pad raw
  have hl : literal.length = t₀ := by simpa [literal, publicBits, length_parameters, Nat.add_assoc] using hf
  have hd : data.length = m := by simp [data, inputData, hl, m, Nat.add_assoc]
  have hr : raw.length = n := by simp only [raw, List.length_append, hd, pad, List.length_replicate]; omega
  have hm : TapeWord.value (digits n m) = data.length := (digits_value (by dsimp [m]; omega)).trans hd.symm
  have hi := digits_value (show routing.length ≤ n by omega)
  obtain ⟨t, ht, htape⟩ := runs (UniversalMachine.tableBits p) (digits n m) (digits n routing.length)
    free pins routing exterior (n-(m+routing.length)) hm hi
  have htab : (UniversalMachine.tableBits p).length ≤ n := by
    have hh : (UniversalMachine.tableBits p).length ≤ (UniversalMachine.programPrefix p).length := by
      simp [UniversalMachine.programPrefix]
    omega
  have hbits : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  change t ≤ 5*raw.length + 10*(UniversalMachine.tableBits p).length + 12*(data.length+routing.length) +
    9*((digits n m).length+(digits n routing.length).length) + 2*(n-(m+routing.length)) + 19 at ht
  simp only [digits, length_wordBits, hr, hd] at ht
  exact ⟨hr, hl, t, by dsimp [m] at *; omega, htape⟩

/-- Processor ports for the input parser and the physical record emitter. -/
abbrev InitPort := Port ⊕ TeamTapeInputEmit.Port

/-- The emitter consumes the actual extracted header. Its other ports hold the staged
address cursor and the growing physical sorting buffer. -/
def emitPort : TeamTapeInputEmit.Port → InitPort
  | .bits => .inl (.cut .header)
  | k => .inr k

private theorem emitPort_inj : Function.Injective emitPort := by
  intro i j h
  cases i <;> cases j <;> simp_all [emitPort]

/-- The joined fixed input splitter and initialization-pair emitter. -/
def parserAndEmitter : FiniteRoutine InitPort :=
  (program.onPorts Sum.inl).followedBy (TeamTapeInputEmit.program.onPorts emitPort)

/-- A staged record buffer and cursor suffice on entry; the emitter's bit port is wired
directly to the output of the parser. Each initialization record is then appended and
the interior routing stack is kept bit for bit. -/
theorem initialize_runs {w H a : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n)
    (s : Stacks TeamTapeInputEmit.Port) (rs : List (WordRecord w))
    (ready : TeamTapeInputEmit.Ready hw H a [] rs s) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    2*(a+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ t out, t ≤ 46*n+19 + TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs t (Sum.elim (initial raw) s) out ∧
        TeamTapeInputEmit.Ready hw H (a+data.length) []
          (rs ++ TeamTapeInputEmit.records w a data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = routing := by
  intro m publicBits literal data pad raw fits cap
  obtain ⟨_, _, t, ht, hr⟩ := run_layout p n t₀ free pins routing exterior hf hsize
  let u := loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ pad) data routing
  let mid : Stacks InitPort := Sum.elim u s
  have parse : (program.onPorts Sum.inl).Runs t (Sum.elim (initial raw) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective hr
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  have r : TeamTapeInputEmit.Ready hw H a data rs (mid ∘ emitPort) :=
    ⟨rfl, ready.cursor, ready.buffer, ready.fields⟩
  obtain ⟨k, v, hk, hrun, hout⟩ := TeamTapeInputEmit.runs r fits cap
  let out := installStacks emitPort mid v
  have hstart : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  have emit := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid hrun
  rw [hstart] at emit
  have he : out ∘ emitPort = v := funext fun k => installStacks_at emitPort_inj mid v k
  exact ⟨_, out, Nat.add_le_add ht hk, parse.followedBy emit, he ▸ hout,
    installStacks_outside mid v (fun k => by cases k <;> simp [emitPort])⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputEntry
section
/-! # From the processor tape alone to its initialized record buffer

In the pinned literal, the public starting address follows the two cut lengths. It is
a padded binary word of width `w`. The public buffer capacity follows as a compact
binary field. This single instruction table starts on the raw tape with empty workspace,
decodes the four public fields, prepares the cursor and buffer, and emits the physical
pairs from the entire RAM initialization segment. The interior routing bytes survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

/-- Parser workspace, public staging parameters and physical record buffer. -/
abbrev Port := TeamTapeInput.Port ⊕ TeamTapeInputEmit.Setup.Port

private abbrev peekPort : Port := .inl (.peek .input)
private abbrev dataPort : Port := .inl (.cut .header)
private abbrev incidentPort : Port := .inl (.cut .incident)

/-- The emitter consumes the extracted initialization segment directly from the parser. -/
def setupPort : TeamTapeInputEmit.Setup.Port → Port
  | .emit .bits => dataPort
  | p => .inr p

private theorem setup_injective : Function.Injective setupPort := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | cases i <;> cases j <;> simp_all [setupPort] | cases i <;> simp_all [setupPort] |
      cases j <;> simp_all [setupPort] | simp_all [setupPort]

private def taggedPorts (dst : Port) : Option Unit → Port
  | none => peekPort
  | some _ => dst

private def tagged (dst : Port) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts dst)

private theorem tagged_runs (dst : Port) (hd : dst ≠ peekPort) (s : Stacks Port) (bs tail : List Bool)
    (hin : s peekPort = Evaluator.InputBank.fieldBits bs ++ tail) (hs : s dst = []) :
    (tagged dst).Runs (3*bs.length+1) s (Function.update (Function.update s peekPort tail) dst bs) := by
  have inj : Function.Injective (taggedPorts dst) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed inj
    (Evaluator.InputBank.readField_runs () bs tail (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame, hd.symm]
  · intro p hp
    have h₁ : p ≠ peekPort := fun e => hp none e.symm
    have h₂ : p ≠ dst := fun e => hp (some ()) e.symm
    simp [h₁, h₂]

private def decodePorts : AffinePin.Index.Port → Port
  | .bits => .inl .bits
  | .high => .inl .high
  | .index => .inr .bucket
  | .tmp => .inl .scratch

/-- Parse both public staging fields, expanding the bucket capacity to a unary tally. -/
def readSetup : FiniteRoutine Port :=
  ((tagged (.inr .start)).followedBy (tagged (.inl .bits))).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- Public staging fields as they appear in the literal, before any variable literal bits. -/
def setupBits (w n a H : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (BurstRAM.wordBits (TeamTapeInputEmit.word w a)) ++
    Evaluator.InputBank.fieldBits (TeamTapeInput.digits n H)

/-- The full deterministic public-input and initialization procedure. -/
def program : FiniteRoutine Port :=
  ((TeamTapeInput.program.onPorts Sum.inl).followedBy readSetup).followedBy
    ((TeamTapeInputEmit.Setup.setup.onPorts setupPort).followedBy
      (TeamTapeInputEmit.program.onPorts (setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)))

private theorem readSetup_runs (w n a H : ℕ) (hH : H ≤ n)
    (tail : List Bool) (s : Stacks Port) (hin : s peekPort = setupBits w n a H ++ tail)
    (hs : s (.inr .start) = []) (hb : s (.inl .bits) = []) (hh : s (.inl .high) = [])
    (ht : s (.inl .scratch) = []) (hc : s (.inr .bucket) = []) :
    let u := Function.update (Function.update (Function.update s peekPort tail)
      (.inr .start) (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
    ∃ t ≤ 3*w + 9*Nat.clog 2 (n+1) + 7*H+4, readSetup.Runs t s u := by
  intro u
  let addr := BurstRAM.wordBits (TeamTapeInputEmit.word w a)
  let bs := TeamTapeInput.digits n H
  let m := Function.update (Function.update s peekPort (Evaluator.InputBank.fieldBits bs ++ tail)) (.inr .start) addr
  let z := Function.update (Function.update m peekPort tail) (.inl .bits) bs
  have first := tagged_runs (.inr .start) (by decide) s addr (Evaluator.InputBank.fieldBits bs ++ tail)
    (by simpa [setupBits, addr, bs, List.append_assoc] using hin) hs
  have second := tagged_runs (.inl .bits) (by decide) m bs tail rfl (by simpa [m] using hb)
  obtain ⟨t, htime, dec⟩ := AffinePin.Index.decode_runs bs
  have hv : TapeWord.value bs = H := TeamTapeInput.digits_value hH
  rw [hv] at dec htime
  have run : (AffinePin.Index.decode.onPorts decodePorts).Runs t z u := by
    apply AffinePin.Index.decode.runs_onPorts_framed (by decide : Function.Injective decodePorts) dec
    · intro i; cases i <;> simp [z, m, decodePorts, AffinePin.Index.bank, hh, hc, ht]
    · intro i; cases i <;> simp [u, decodePorts, AffinePin.Index.bank, hb, hh, ht]
    · intro k hk
      have kb : k ≠ .inl .bits := fun e => hk .bits e.symm
      have kc : k ≠ .inr .bucket := fun e => hk .index e.symm
      by_cases kp : k = peekPort <;> by_cases ka : k = .inr .start <;>
        simp_all [z, m, u, addr]
  refine ⟨_, ?_, (first.followedBy second).followedBy run⟩
  simp only [addr, bs, TeamTapeInput.digits, length_wordBits] at htime ⊢
  omega

/-- Exact physical startup from the raw tape, with no preloaded cursor, buffer or width.
The caller can now append its ordinary/burst probe records and subsequently close and sort
the same buffer. The retained routing bits are independently available to that caller. -/
theorem runs {w : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ a H : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool)) (hH : H ≤ n)
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2 +
      (setupBits w n a H ++ free).length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let pub := TeamTapeInput.parameters (TeamTapeInput.digits n m) (TeamTapeInput.digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ pub ++ (setupBits w n a H ++ free)
    let data := TeamTapeInput.inputData literal exterior pins
    let pad := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ pad
    2*(a+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
    ∃ t out, t ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
        (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
      program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready hw H (a+data.length) [] (TeamTapeInputEmit.records w a data)
        (out ∘ setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out incidentPort = routing ∧
      out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) ∧
      out peekPort = free ++ exterior.flatten ++ pins ++ routing ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate H true := by
  intro m pub lit data pad raw fits cap
  let tail := free ++ exterior.flatten ++ pins ++ routing ++ pad
  let parsed := TeamTapeInput.loaded (UniversalMachine.programPrefix p) (setupBits w n a H ++ tail) data routing
  let s : Stacks Port := Sum.elim parsed (fun _ => [])
  obtain ⟨_, _, t, htime, run⟩ := TeamTapeInput.run_layout p n t₀ (setupBits w n a H ++ free)
    pins routing exterior hf hsize
  have parse : (TeamTapeInput.program.onPorts Sum.inl).Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s := by
    apply TeamTapeInput.program.runs_onPorts_framed Sum.inl_injective run
    · exact fun _ => rfl
    · intro k; cases k <;> first | rfl | (rename_i p'; cases p' <;> simp [s, parsed, TeamTapeInput.loaded, tail, data, lit, pub, m, pad, List.append_assoc])
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  obtain ⟨t', ht', read⟩ := readSetup_runs w n a H hH tail s rfl rfl rfl rfl rfl rfl
  let u := Function.update (Function.update (Function.update s peekPort tail) (.inr .start)
    (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
  have su : u ∘ setupPort = TeamTapeInputEmit.Setup.input w H a data := by
    funext i
    rcases i with _ | _ | k <;> first | rfl | (cases k <;> rfl)
  let v := installStacks setupPort u (TeamTapeInputEmit.Setup.prepared w H a data)
  have setup := TeamTapeInputEmit.Setup.setup.runs_onPorts setup_injective u (TeamTapeInputEmit.Setup.setup_runs w H a data)
  rw [← su, installStacks_eq setup_injective u (u ∘ setupPort) (fun _ => rfl)] at setup
  let small := setupPort ∘ TeamTapeInputEmit.Setup.Port.emit
  have sv : v ∘ small = TeamTapeInputEmit.Setup.prepared w H a data ∘ TeamTapeInputEmit.Setup.Port.emit :=
    funext fun i => installStacks_at setup_injective u _ _
  have ready : TeamTapeInputEmit.Ready hw H a data [] (v ∘ small) := sv.symm ▸ TeamTapeInputEmit.Setup.ready hw H a data
  obtain ⟨k, smallOut, hk, hr, hfinal⟩ := TeamTapeInputEmit.runs ready fits (by simpa using cap)
  let out := installStacks small v smallOut
  have inj : Function.Injective small := setup_injective.comp (fun _ _ => TeamTapeInputEmit.Setup.Port.emit.inj)
  have emit := TeamTapeInputEmit.program.runs_onPorts inj v hr
  rw [installStacks_eq inj v (v ∘ small) (fun _ => rfl)] at emit
  have he : out ∘ small = smallOut := funext fun i => installStacks_at inj v smallOut i
  have outside : ∀ i, setupPort i ≠ incidentPort := by
    rintro (_ | _ | k)
    · simp [setupPort]
    · simp [setupPort]
    · cases k <;> simp [setupPort, incidentPort, dataPort]
  have hx : out incidentPort = routing := (installStacks_outside v smallOut (fun i => outside (.emit i))).trans
    (installStacks_outside u _ outside)
  have preserved (i : TeamTapeInput.Port) (hi : i ≠ .cut .header) : out (.inl i) = u (.inl i) := by
    have h : ∀ j, setupPort j ≠ .inl i := by
      rintro (_ | _ | j)
      · simp [setupPort]
      · simp [setupPort]
      · cases j <;> simp [setupPort, dataPort, hi.symm]
    exact (installStacks_outside v smallOut (fun j => h (.emit j))).trans (installStacks_outside u _ h)
  have hs : out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .start)
  have hb : out (.inr .bucket) = List.replicate H true :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .bucket)
  exact ⟨_, out, Nat.add_le_add (Nat.add_le_add htime ht') (Nat.add_le_add_left hk _),
    (parse.followedBy read).followedBy (setup.followedBy emit), by change TeamTapeInputEmit.Ready _ _ _ _ _ (out ∘ small); rw [he]; simpa only [List.nil_append] using hfinal, hx, hs,
    preserved (.peek .input) (by decide), preserved .bits (by decide),
    preserved .high (by decide), preserved .scratch (by decide), hb⟩

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI
end
