-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.TeamSitePorts
import OAI.Fused.B0195
import OAI.Computability.BorderVNP.TeamContractionLayout
import OAI.Fused.B0194x0
import OAI.Fused.B0194x2

-- SOURCE OAI.Computability.BorderVNP.TeamSitePrivate
section
/-! # Private macro execution inside the signed processor

The same finite alphabet, entry, input tape and native transition table determine
the RAM's private evaluator and its physical bit-stack code. A private halt returns
one of the three signed weights after clearing every private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {m g w r k : ℕ}

/-- A fixed native private subroutine. Its architecture and code are independent
of the input length, the processor count and the clock. -/
structure Macro (Q Γ : Type) (m g : ℕ) where
  /-- Encoding of symbols on synchronized bit tracks. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each input bit. -/
  digit : Bool → Γ
  /-- Tape receiving the consecutive RAM words. -/
  inputTape : Fin m
  /-- Native program with deterministic transitions, private guesses and signed halts. -/
  table : TapeTable Q Γ m
  /-- Initial control state. -/
  start : Q

/-- Private initial tapes built from the actual values read by the burst. -/
def Macro.initial (M : Macro Q Γ m g) (vs : List (Word w)) : Fin (m*g) → Track :=
  tracks M.alphabet (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- The native evaluator used in the outer RAM's instruction semantics. -/
noncomputable def Macro.eval (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool) :
    Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) bits).map
    (fun z => TeamPrivateCall.sign z.1)

/-- A signed RAM result uses exactly the bits on a bounded native path. -/
theorem Macro.eval_iff (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) (bits : List Bool)
    (result : TeamRAM.Sign) :
    M.eval fuel vs bits = some result ↔
      ∃ n < fuel, ∃ out u, Run (trackTable M.alphabet M.table) n M.start (M.initial vs) bits out u ∧
        TeamPrivateCall.sign out = result := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hn, hs⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,hf,run⟩ := TeamPrivateCall.evaluate_spec hn
    exact ⟨n,hf,out,u,run,hs⟩
  · rintro ⟨n, hf, out, u, run, h⟩
    simp [Macro.eval, TeamPrivateCall.evaluate_of_run run hf, h]

/-- The actual private machine reaches a native halt on every branch within the
given number of native clock checks. -/
def Macro.bounded (M : Macro Q Γ m g) (fuel : ℕ) (vs : List (Word w)) : Prop :=
  TeamPrivateValue.TapeStops M.table M.alphabet.blank fuel M.start
    (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs))

/-- All possible private prefixes come from the native program even when its
fresh branch supply is chosen after all RAM probe guesses. -/
theorem Macro.prefix_run (M : Macro Q Γ m g) {fuel : ℕ} (vs : List (Word w))
    (bound : M.bounded fuel vs) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < fuel ∧ ∃ out u, Run (trackTable M.alphabet M.table) n M.start
      (M.initial vs) (takeBits s a) out u ∧ M.eval fuel vs (takeBits s a) = some (TeamPrivateCall.sign out) := by
  obtain ⟨a,n,ha,hn,out,u,run⟩ := private_prefix (P := trackTable M.alphabet M.table)
    ((TeamPrivateValue.track_stops_iff _ _ _ _ _).2 bound) s
  exact ⟨a,n,ha,hn,out,u,run,(M.eval_iff ..).2 ⟨n,hn,out,u,run,rfl⟩⟩

/-- Native macro compiler wired directly to the site burst input and its private scratch. -/
noncomputable def Macro.rows (M : Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (TeamPrivateCompiler.Control Q m g) :=
  fun q => (TeamPrivateCompiler.code M.alphabet M.digit M.inputTape M.table M.start q).rename privateTape id

/-- Replaying the real call in the site bank consumes exactly its own native choices.
Only the private workspace is erased, so the outer program and the already emitted
probe records survive the return. -/
theorem Macro.run (M : Macro Q Γ m g) (vs : List (Word w)) {n choices out u}
    (h : Run (trackTable M.alphabet M.table) n M.start (M.initial vs) choices out u)
    (rest : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ privateTape = TeamPrivateInput.initial (TeamPrivateCall.inputBits vs)) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+5,
      StackRuns (replay M.rows) t (.load .start, choices++rest) base (.result out,rest)
        (installStacks privateTape base (fun _ => [])) := by
  let bs := TeamPrivateCall.inputBits vs
  have src := TeamPrivateCompiler.run_input M.alphabet M.digit M.inputTape M.table M.start bs h rest
  have time := TeamPrivateCompiler.run_input_cost_le M.alphabet M.digit M.inputTape M.table M.start bs h
  have lift := TeamLink.replay_lift src M.rows privateTape privateTape_injective id base (fun _ _ => rfl)
  have he := installStacks_eq privateTape_injective base (TeamPrivateInput.initial bs) (congrFun ready)
  rw [show bs.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,time, by simpa only [id_eq, he] using lift⟩

end TeamSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedMacro
section
/-! # Timed private macro calls on the physically gathered RAM words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices
open TeamPrivateTimeout TeamPrivateCall

variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- The true symbol tapes loaded from the burst, extended by the independently
prepared unary meter on tape zero. -/
def timedSymbols (n : ℕ) (vs : List (Word w)) :=
  timedTapes M.alphabet.blank mark [] n
    (input M.alphabet.blank M.digit M.inputTape (inputBits vs))

/-- The private tracks after data loading and trusted timer installation. -/
noncomputable def timedInitial (n : ℕ) (vs : List (Word w)) :=
  tracks M.alphabet (M.timedSymbols mark n vs)

/-- The transition table in the actual native bit-track control. -/
noncomputable def timedTable :=
  trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)

/-- Signed result of the native timed call, with the exact private path bits. -/
noncomputable def timedEval (n : ℕ) (vs : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (evaluate (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) bits).map (fun z => sign z.1)

/-- Uniform clock for all bit tracks on every burst, even a malformed one. -/
theorem timedStops (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) :
    TeamPrivateValue.Stops (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) :=
  (TeamPrivateValue.track_stops_iff ..).2 (stops M.alphabet.blank mark M.table hmark n M.start [] _)

/-- On a bounded original call the timed code gives precisely the same result
for every string, including zero paths and surplus unused bits. -/
theorem timedEval_eq (n : ℕ) (vs : List (Word w)) (bits : List Bool)
    (bound : M.bounded (n+1) vs) : M.timedEval mark n vs bits = M.eval (n+1) vs bits := by
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table) (n+1)
    M.start (M.timedSymbols mark n vs) bits
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet M.table (n+1) M.start ts bits
  have eq := timed.trans ((symbolEval_at_stops M.alphabet.blank mark M.table n M.start [] ts bits bound).trans raw.symm)
  simpa only [Option.map_map,Function.comp_def,Macro.timedEval,Macro.eval,timedTable,timedInitial,
    Macro.initial,ts] using congrArg (Option.map sign) eq

/-- Every infinite branch supply yields a native prefix spelling by
the original transition table and the true per-call clock. The witness also
covers the zero path generated by an expired meter. -/
theorem timed_prefix_run (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) (s : Supply) :
    ∃ a t, a ≤ t ∧ t < n+1 ∧ ∃ out u, Run (M.timedTable mark) t M.start (M.timedInitial mark n vs)
      (takeBits s a) out u ∧ M.timedEval mark n vs (takeBits s a) = some (sign out) := by
  obtain ⟨a,t,hat,ht,out,u,hr⟩ := private_prefix (M.timedStops mark hmark n vs) s
  refine ⟨a,t,hat,ht,out,u,hr,?_⟩
  simp [timedEval,evaluate_of_run hr ht]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedReplay
section
/-! # Exact RAM path spellings for the fixed timed private table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateCall TeamPrivateFragment TeamPrivateTimeout
variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- Exact bounded physical paths witnessing all three return weights on an arbitrary burst. -/
theorem timedEval_iff (N : ℕ) (vs : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    M.timedEval mark N vs bits = some s ↔ ∃ n ≤ N, ∃ out u,
      Run (M.timedTable mark) n M.start (M.timedInitial mark N vs) bits out u ∧ sign out = s := by
  constructor
  · intro h
    obtain ⟨⟨out,u⟩, hval, hout⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn, hr⟩ := evaluate_spec hval
    exact ⟨n,by omega,out,u,hr,hout⟩
  · rintro ⟨n,hn,out,u,hr,rfl⟩
    simp [timedEval,evaluate_of_run hr (Nat.lt_succ_of_le hn)]

private theorem sign_some_iff (z : Option (Option Bool)) (b : Bool) :
    z.map sign = some (sign (some b)) ↔ z.join = some b := by
  rcases z with _ | (_ | (_ | _)) <;> cases b <;> decide

/-- For each nonzero sign and every burst and choice string, the fixed timed program
recognizes exactly the original native paths with that sign. -/
theorem timedEval_signed (hmark : M.alphabet.blank ≠ mark) (N : ℕ) (vs : List (Word w))
    (bits : List Bool) (s : TeamRAM.Sign) (hs : s ≠ .zero) :
    M.timedEval mark N vs bits = some s ↔ M.eval (N+1) vs bits = some s := by
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  let timed := symbolEval (TeamPrivateTimeout.table M.alphabet.blank mark M.table)
    M.alphabet.blank (N+1) M.start (M.timedSymbols mark N vs) bits
  let raw := symbolEval M.table M.alphabet.blank (N+1) M.start ts bits
  have ht : M.timedEval mark N vs bits = timed.map sign := by
    simpa only [timedEval,timedTable,timedInitial,timed,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet _ (N+1) M.start (M.timedSymbols mark N vs) bits)
  have hr : M.eval (N+1) vs bits = raw.map sign := by
    simpa only [Macro.eval,Macro.initial,raw,ts,Option.map_map,Function.comp_def] using
      congrArg (Option.map sign) (symbolEval_tracks M.alphabet M.table (N+1) M.start ts bits)
  have he : timed.join = raw.join := symbolEval_signed M.alphabet.blank mark M.table hmark N M.start [] ts bits
  obtain ⟨b, rfl⟩ : ∃ b, s = sign (some b) := by
    cases s with
    | plus => exact ⟨false,rfl⟩
    | minus => exact ⟨true,rfl⟩
    | zero => contradiction
  rw [ht,hr,sign_some_iff,sign_some_iff,he]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionReplay
section
/-! # Finite dictionary of signed accepting stack witnesses

The dictionary contains only the exact consumed bits of a branch, with its actual terminal
sign. Distinct children of the same binary instruction keep different leading bits even
when their destinations and all subsequent tape contents agree. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K]

private def prepend (b : Bool) : (List Bool × Bool) ↪ List Bool × Bool where
  toFun p := (b :: p.1,p.2)
  inj' := by rintro ⟨x,s⟩ ⟨y,t⟩ h; simpa using h

private theorem branches_disjoint (l h : Finset (List Bool × Bool)) :
    Disjoint (l.map (prepend false)) (h.map (prepend true)) := by
  rw [Finset.disjoint_left]
  rintro _ hl hh
  obtain ⟨⟨xs,s⟩,_,rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨⟨ys,t⟩,_,eq⟩ := Finset.mem_map.mp hh
  change (true::ys,t) = (false::xs,s) at eq
  simp at eq

private theorem mem_branch (b c : Bool) (bs : List Bool) (z : Bool) (l : Finset (List Bool × Bool)) :
    (c::bs,z) ∈ l.map (prepend b) ↔ b = c ∧ (bs,z) ∈ l := by
  constructor
  · intro h; obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.mp h
    simp [prepend] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨rfl,hm⟩
  · rintro ⟨rfl,h⟩; exact Finset.mem_map.mpr ⟨(bs,z),h,rfl⟩

private theorem nil_not_branch (b z : Bool) (l : Finset (List Bool × Bool)) :
    ([],z) ∉ l.map (prepend b) := by
  intro h; obtain ⟨⟨xs,s⟩,_,eq⟩ := Finset.mem_map.mp h
  change (b :: xs,s) = ([],z) at eq
  simp at eq

/-- All actual accepting leaves at this clock, retaining each branch's consumed bit list
and the negative flag of its terminal control state. -/
def leaves (C : StackCode K Q) (negative : Q → Bool) : ℕ → Q → Stacks K → Finset (List Bool × Bool)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C negative n u (Function.update s i (b::s i))
    | .pop i f => leaves C negative n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C negative n u s
    | .choose low high => (leaves C negative n low s).map (prepend false) ∪
        (leaves C negative n high s).map (prepend true)
    | .halt ok => if ok then {([],negative q)} else ∅

/-- Signed stack value is exactly the integer sum over this finite dictionary. -/
theorem paths_eq_sum (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K) :
    TeamStack.paths C negative t q s = ∑ x ∈ leaves C negative t q s, TeamTape.haltWeight true x.2 := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,leaves]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      simp only [TeamStack.paths,leaves,op,ih]
      rw [Finset.sum_union (branches_disjoint _ _), Finset.sum_map, Finset.sum_map]
      rfl
    | halt b => cases b <;> simp [TeamStack.paths,leaves,op,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,leaves,op,ih]

private def signAt (negative : Q → Bool) (q : Q × List Bool) : Option Bool :=
  if q.2.isEmpty then some (negative q.1) else none

private theorem mem_iff_observe (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ observe (replay C) (signAt negative) t (q,bs) s = some z := by
  induction t generalizing q s bs with
  | zero => simp [leaves,observe]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      cases bs with
      | nil =>
        simp only [leaves,op,Finset.mem_union,nil_not_branch,false_or,observe,replay]
        simp
      | cons b bs =>
        simp only [leaves,op,Finset.mem_union,mem_branch,observe,replay]
        cases b <;> simp [ih]
    | halt ok => cases ok <;> cases bs <;> simp [leaves,op,observe,replay,signAt,eq_comm]
    | _ => simp [leaves,op,observe,replay,Function.comp_def,ih]

/-- Membership is equivalent to a literal deterministic replay consuming exactly this
choice string and reaching the indicated sign at an accepting control, before timeout. -/
theorem mem_leaves_iff (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ ∃ m < t, ∃ u out,
      StackRuns (replay C) m (q,bs) s (u,[]) out ∧ C u = .halt true ∧ negative u = z := by
  rw [mem_iff_observe,observe_iff]
  constructor
  · rintro ⟨m,hm,⟨u,tail⟩,out,run,hr,hz⟩
    cases tail with
    | cons b bs => simp [signAt] at hz
    | nil =>
      have hneg : negative u = z := by simpa [signAt] using hz
      have hsrc : C u = .halt true := by
        cases h : C u <;> simp [replay,h] at hr ⊢
        exact hr
      exact ⟨m,hm,u,out,run,hsrc,hneg⟩
  · rintro ⟨m,hm,u,out,run,hr,hz⟩
    exact ⟨m,hm,(u,[]),out,run,by simp [replay,hr],by simp [signAt,hz]⟩

/-- No consumed tape has two accepting terminal signs. -/
theorem sign_unique (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {x y : Bool} (hx : (bs,x) ∈ leaves C negative t q s)
    (hy : (bs,y) ∈ leaves C negative t q s) : x = y :=
  Option.some.inj (((mem_iff_observe ..).mp hx).symm.trans ((mem_iff_observe ..).mp hy))

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionNative
section
/-! # Signed team values as finite sums over actual replay leaves

One fixed table is compiled once, before the input length is chosen. Each copy of the
universal processor observes its own actual program prefix and data. At any sufficiently
large common length the signed team value is the finite sum of products of terminal
weights over one interior assignment and one exact physical replay leaf per processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Filter
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type} {K Q : Type}
variable [DecidableEq K] [Fintype K] [Fintype Q]

private theorem list_input (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (G.word pin ext int u j) = G.input pin ext int u j :=
  G.read_bits pin ext (fun _ => int) u j

/-- The literal code in all sufficiently long physical slots has precisely the signed
stack value of its own input, including that code and its complete public literal. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext int team j, signedCount (G.word pin ext int team j) =
        TeamStack.paths C negative (n^u) start
          (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [TeamClocked.eventually_prefix_value input u hu clock C negative start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw : List.ofFn word = G.program ++ payload := (list_input ..).trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg, ← hraw] at hc
  have hout : raw = List.ofFn word := (list_input ..).symm
  change signedCount word = TeamStack.paths C negative (n^u) start (StackCompiler.labeledInput input raw)
  rw [hout]
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
    using hc

/-- Finite family of local replay leaves, indexed by each processor's own consumed
choices and terminal sign for the specified interior links. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (negative : Q → Bool) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) :=
  Replay.leaves C negative (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Reindex the team's actual universal coefficients by independent local accepting
replays. The one common length threshold works for all numbers of processors, shared
wire types, assigned links, and live pins. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext team, G.value pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C negative start u pin ext int team j),
            ∏ j, TeamTape.haltWeight true (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C negative start] with n atLength
  intro R r t d link inner Edge _ G hG pin ext team
  unfold Wiring.value
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C negative start u pin ext int team j)) =>
    TeamTape.haltWeight true z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [atLength _ _ _ _ _ _ _ G hG,Replay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) (fun x => TeamTape.haltWeight true x.2)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamReplay
section
/-! # Exact field-valued replay leaves

A dictionary key records exactly the binary instructions taken on a bounded stack
execution. Its value is the field element returned by the accepting state. An accepted
zero is a dictionary entry. A rejecting instruction or a timeout has no entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

private def consChoice {V : Type*} (b : Bool) : (List Bool × V) ↪ List Bool × V where
  toFun z := (b :: z.1, z.2)
  inj' := by rintro ⟨xs,u⟩ ⟨ys,v⟩ eq; simpa using eq

private theorem disjoint_prefix {V : Type*} (lo hi : Finset (List Bool × V)) :
    Disjoint (lo.map (consChoice false)) (hi.map (consChoice true)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨xs,u⟩,_,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨ys,v⟩,_,eq⟩ := Finset.mem_map.mp hq
  change (true :: ys,v) = (false :: xs,u) at eq
  simp at eq

private theorem mem_prefix {V : Type*} (b : Bool) (bs : List Bool) (v : V)
    (l : Finset (List Bool × V)) :
    (bs,v) ∈ l.map (consChoice b) ↔ ∃ tail, bs = b :: tail ∧ (tail,v) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨ys,u⟩,hu,he⟩ := Finset.mem_map.mp h
    change (b :: ys,u) = (bs,v) at he
    cases he
    exact ⟨ys,rfl,hu⟩
  · rintro ⟨tail,rfl,h⟩
    exact Finset.mem_map.mpr ⟨(tail,v),h,rfl⟩

/-- Exact choice strings paired with their field output, up to the given tick bound.
The leading choice bit keeps the child dictionaries disjoint. -/
def leaves (C : StackCode K Q) (w : Q → F) : ℕ → Q → Stacks K → Finset (List Bool × F)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C w n u (Function.update s i (b :: s i))
    | .pop i f => leaves C w n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C w n u s
    | .choose l h => (leaves C w n l s).map (consChoice false) |>.disjUnion
        ((leaves C w n h s).map (consChoice true)) (disjoint_prefix ..)
    | .halt ok => if ok then {([],w q)} else ∅

/-- At a binary row the first consumed bit uniquely determines the child dictionary. -/
theorem mem_choose_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (l h : Q) (op : C q = .choose l h) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w (t+1) q s ↔
      (∃ tail, bs = false :: tail ∧ (tail,v) ∈ leaves C w t l s) ∨
      (∃ tail, bs = true :: tail ∧ (tail,v) ∈ leaves C w t h s) := by
  rw [leaves,op]
  simp only [Finset.mem_disjUnion,mem_prefix]

/-- The sum of the accepting dictionary entries is the native stack field value. -/
theorem paths_eq_sum [Field F] (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q) (s : Stacks K) :
    FieldStack.paths C w t q s = ∑ p ∈ leaves C w t q s, p.2 := by
  induction t generalizing q s with
  | zero => simp [FieldStack.paths, leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h => simp only [FieldStack.paths, leaves, op, ih, Finset.sum_disjUnion, Finset.sum_map]; rfl
    | halt b => cases b <;> simp [FieldStack.paths, leaves, op]
    | _ => simp [FieldStack.paths, leaves, op, ih]

private theorem mem_test_iff [DecidableEq F] (C : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔
      (bs,true) ∈ TeamContraction.Replay.leaves C (fun u => decide (w u = v)) t q s := by
  induction t generalizing q s bs with
  | zero => simp [leaves,TeamContraction.Replay.leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h =>
      let check := fun u => decide (w u = v)
      rw [leaves,TeamContraction.Replay.leaves,op]
      change (bs,v) ∈ ((leaves C w t l s).map (consChoice false)).disjUnion
        ((leaves C w t h s).map (consChoice true)) _ ↔
        (bs,true) ∈ (TeamContraction.Replay.leaves C check t l s).map (consChoice false) ∪
          (TeamContraction.Replay.leaves C check t h s).map (consChoice true)
      simp only [Finset.mem_disjUnion,Finset.mem_union,mem_prefix,ih,check]
    | halt b => cases b <;> simp [leaves, TeamContraction.Replay.leaves,op,eq_comm]
    | _ => simp [leaves,TeamContraction.Replay.leaves,op,ih]

/-- A dictionary entry is exactly a native accepting replay at the stated clock, with
all of its choice bits consumed and the indicated scalar returned by its terminal state. -/
theorem mem_leaves_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔ ∃ k < t, ∃ u out,
      StackRuns (replay C) k (q,bs) s (u,[]) out ∧ C u = .halt true ∧ w u = v := by
  classical
  rw [mem_test_iff, TeamContraction.Replay.mem_leaves_iff]
  simp

/-- A complete consumed choice tape determines at most one field output, including zero. -/
theorem output_unique (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {v v' : F}
    (hv : (bs,v) ∈ leaves C w t q s) (hv' : (bs,v') ∈ leaves C w t q s) : v = v' := by
  obtain ⟨_,_,u,_,run,halt,rfl⟩ := (mem_leaves_iff ..).mp hv
  obtain ⟨_,_,u',_,run',halt',rfl⟩ := (mem_leaves_iff ..).mp hv'
  have he := TeamContraction.Replay.terminal_unique run run'
    (show replay C (u,[]) = .halt true by simp [replay,halt])
    (show replay C (u',[]) = .halt true by simp [replay,halt'])
  exact congrArg w (congrArg Prod.fst he.2.1)

end FieldReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProductReplay
section
/-! # Bijection on physical choice tapes under field instrumentation

The field accumulator changes only the next control label. Supplying the same
choice bits to the original and augmented stack programs yields identical
stacks and elapsed time, and one uniquely determined final field element.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment
open private step_unique from OAI.Fused.B0195
variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

omit [DecidableEq K] in
private theorem replay_row (c : StackCode K Q) (w : Q → F) (q : Q) (bs : List Bool) (acc : F) :
    replay (productCode c w) ((q,Fintype.equivFin F acc),bs) =
      (replay c (q,bs)).rename id (fun z => ((z.1,Fintype.equivFin F (acc*w q)),z.2)) := by
  cases op : c q with
  | choose l h => cases bs with
    | nil => simp [replay,productCode,op,StackOp.rename]
    | cons b bs => cases b <;> simp [replay,productCode,op,StackOp.rename]
  | _ => simp [replay,productCode,op,StackOp.rename,Function.comp_def]

private theorem lift_step (c : StackCode K Q) (w : Q → F) {q s u out}
    (h : StackStep (replay c) q s u out) (acc : F) :
    StackStep (replay (productCode c w)) ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F (acc*w q.1)),u.2) out := by
  cases h with
  | push h => exact .push (by rw [replay_row,h]; rfl)
  | @pop k f h =>
    exact .pop (k := k) (f := fun b => (((f b).1,Fintype.equivFin F (acc*w q.1)),(f b).2))
      (by rw [replay_row,h]; rfl)
  | goto h => exact .goto (by rw [replay_row,h]; rfl)

/-- Every replay on the original program has a field-augmented replay with exactly
the same steps, consumed choice suffix and stack contents. -/
theorem replay_lift (c : StackCode K Q) (w : Q → F) {q s u out t}
    (h : StackRuns (replay c) t q s u out) (acc : F) :
    ∃ v : F, StackRuns (replay (productCode c w)) t ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F v),u.2) out := by
  induction h generalizing acc with
  | nil => exact ⟨acc,.nil ..⟩
  | cons step _ ih =>
    obtain ⟨v,tail⟩ := ih (acc * w _)
    exact ⟨v,.cons (lift_step c w step acc) tail⟩

/-- Forgetting the finite control's accumulator recovers the literal original replay. -/
theorem replay_project (c : StackCode K Q) (w : Q → F) {q s u out t bs rest v v'}
    (h : StackRuns (replay (productCode c w)) t ((q,v),bs) s ((u,v'),rest) out) :
    StackRuns (replay c) t (q,bs) s (u,rest) out := by
  have lift := TeamLink.replay_lift h c id Function.injective_id Prod.fst s (by
    rintro ⟨z,i⟩ _
    simp only [productCode]
    cases c z <;> rfl)
  have same (b : Stacks K) : installStacks id s b = b := funext fun i => installStacks_at Function.injective_id s b i
  simpa only [same] using lift

private theorem same_end {R : Type} {C : StackCode K R} {t q s u v out out'}
    (h : StackRuns C t q s u out) (h' : StackRuns C t q s v out') : u = v ∧ out = out' := by
  induction h with
  | nil => cases h'; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases h' with
    | cons step' tail =>
      have eq : _ ∧ _ := show _ from step_unique step step'
      obtain ⟨rfl,rfl⟩ := eq
      exact ih tail

/-- There is a bijection on bounded executions and the final accumulator is
unique even when it is zero. No additional choice tape is required. -/
theorem replay_unique_iff (c : StackCode K Q) (w : Q → F) (t : ℕ) (q u : Q) (bs rest : List Bool)
    (s out : Stacks K) (acc : F) :
    (∃! v : F, StackRuns (replay (productCode c w)) t ((q,Fintype.equivFin F acc),bs) s
      ((u,Fintype.equivFin F v),rest) out) ↔ StackRuns (replay c) t (q,bs) s (u,rest) out := by
  constructor
  · rintro ⟨v,h,_⟩; exact replay_project c w h
  · intro h
    obtain ⟨v,hv⟩ := replay_lift c w h acc
    refine ⟨v,hv,?_⟩
    intro u hu
    apply (Fintype.equivFin F).injective
    exact congrArg (fun z => z.1.2) (same_end hu hv).1

omit [DecidableEq K] in
private theorem halt_iff (c : StackCode K Q) (w : Q → F) (q : Q) (v : Fin (Fintype.card F)) :
    productCode c w (q,v) = .halt true ↔ c q = .halt true := by
  cases op : c q <;> simp [productCode,op]

/-- The accepting field leaves and signed leaves have precisely the same physical
choice tapes at the same clock. -/
theorem accepting_choices_iff (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (acc : F) :
    (∃ v, (bs,v) ∈ FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) ↔
      ∃ sg, (bs,sg) ∈ TeamContraction.Replay.leaves c neg t q s := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk,⟨u,acc'⟩,out,run,halt,_⟩ := (FieldReplay.mem_leaves_iff ..).mp hv
    exact ⟨neg u,(TeamContraction.Replay.mem_leaves_iff ..).mpr ⟨k,hk,u,out,replay_project c w run,
      (halt_iff ..).mp halt,rfl⟩⟩
  · rintro ⟨sg,hm⟩
    obtain ⟨k,hk,u,out,run,halt,_⟩ := (TeamContraction.Replay.mem_leaves_iff ..).mp hm
    obtain ⟨v,hr⟩ := replay_lift c w run acc
    exact ⟨_,(FieldReplay.mem_leaves_iff ..).mpr ⟨k,hk,_,out,hr,(halt_iff ..).mpr halt,rfl⟩⟩

/-- Match each original signed accepting leaf with the unique instrumented leaf
having exactly the same physical choice tape. -/
noncomputable def leafEquiv (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) :
    ↥(TeamContraction.Replay.leaves c neg t q s) ≃
    ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) := by
  let forward (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mpr ⟨x.val.2,x.property⟩
  let backward (x : ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mp ⟨x.val.2,x.property⟩
  refine { toFun := fun x => ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩
           invFun := fun x => ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact TeamContraction.Replay.sign_unique c neg t q s x.val.1 (backward ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩).choose_spec x.property
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact FieldReplay.output_unique _ _ _ _ _ x.val.1 (forward ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩).choose_spec x.property

/-- Matching leaves preserves the entire consumed bit list. -/
theorem leafEquiv_choices (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :
    ((leafEquiv c w term neg t q s acc) x).val.1 = x.val.1 := rfl

end FieldStack

end BorderVNP
end Computability
end OAI
end
