-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0002
import OAI.Fused.B0348ba
import OAI.Fused.B0305x0
import OAI.Fused.B0339
import OAI.Fused.B0305x1
import OAI.Fused.B0300x5
import OAI.Fused.B0350ba
import OAI.Fused.B0358
import OAI.Fused.W0004

-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedEnriched
section
/-! # The physical site epoch on the complete assigned state

The circuit and the geometry use one enriched program on the very same
subdivided leaves. Its terminal index identifies the full saved state and
the final physical site motion on that state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget)

/-- A site-to-site execution of the actual named program, from the installed
subdivisions through the chosen physical motion of each terminal histogram. -/
structure EnrichedExecution where
  /-- Complete public state on each installed subdivision. -/
  flat : Fin (S.fanIn^S.rounds) → A 0
  /-- Genuine geometric subdivision of its given site network. -/
  initialSites : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (route i).potential S.weight
  /-- Actual terminal motion chosen on each stored pin vector. -/
  selected : F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ q, S.Minimizes (F.terminal flat q) (selected q)
  /-- Physical return value of this same execution. -/
  output : EnrichedOutput F flat initialSites selected

namespace EnrichedExecution

variable {F input route} (run : EnrichedExecution F input route)

/-- Public number of an actual enriched terminal histogram. -/
noncomputable def enum := (Fintype.equivFin (F.Hist run.flat)).symm

/-- The returned site expansion on the supplied valued inputs. Its term
numbering enumerates the full enriched history, including all multiplicities. -/
noncomputable def expansion : SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (F.Hist run.flat)
  pack q := flattenPack S.rounds (F.terminal run.flat (run.enum q)).pack
  routes q := (run.output.out (run.enum q)).routes.flatten
  tensor x := by
    have h := run.output.tensor x
    rw [funext run.originalPack] at h
    exact h.trans (run.enum.sum_comp (fun i => (flattenPack S.rounds (F.terminal run.flat i).pack).tensor x)).symm
  bound q := by
    have h := run.output.bound (run.enum q)
    rwa [funext run.originalPotential] at h

/-- The exact branch count fields, with no conversion through another machine's
choice type. -/
noncomputable def word {w : ℕ → ℕ} (room : F.Fits w) (q : F.Hist run.flat) :=
  flatWord (F.codec room) run.flat q

/-- An accepted branch specifies one actual enriched histogram. -/
theorem word_injective {w : ℕ → ℕ} (room : F.Fits w) : Function.Injective (run.word room) :=
  flatWord_injective (F.codec room) run.flat

variable {w : ℕ → ℕ} (room : F.Fits w) {W : ℕ → Type} [∀ i, Fintype (W i)]
    (rep : Represents A W) (step : Steps S.fanIn S.rounds W
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w))
    (ok : LocalCorrect (F.codec room) rep step) {X V : Type} [Fintype X] [Fintype V]
    (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0)) (post : Frame (X ⊕ W S.rounds) V)
    (x : X → Bool) (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (run.flat i))

/-- The exact enriched root, including its assigned words, before final site routing. -/
noncomputable abbrev root (q : F.Hist run.flat) := (flatChoice F.system run.flat).term q

include ok start in
/-- The validity output tests exactly the physical histograms of this execution.
On their true words the inner circuit represents the entire stored state. -/
theorem checked (g : Slot S.fanIn
    (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    ((wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
      ∀ q, g = run.word room q →
        rep S.rounds (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j)) (run.root q) := by
  rw [wrappedEpoch_flag]
  exact flatEpoch_correct (F.codec room) rep step ok run.flat (fun i j => pre.eval x (i,j)) start g

include ok start in
/-- The actual post-frame receives this very root's stored pin assignment.
Its output therefore describes the corresponding flattened pack and site routes. -/
theorem correct
    (result : (V → Bool) → (p : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes p (Cube D) (d+1) S.budget → Prop)
    (finish : ∀ q z, rep S.rounds z (run.root q) →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten)
    (g : Slot S.fanIn
      (Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level d) e.count w) S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word room q) ∧
    ∀ q, g = run.word room q → result (fun j => f.eval (Sum.elim x g) (.inl j))
      (flattenPack S.rounds (F.terminal run.flat q).pack) (run.output.out q).routes.flatten := by
  intro f
  obtain ⟨guard,stored⟩ := run.checked room rep step ok pre post x start g
  refine ⟨guard,fun q hq => ?_⟩
  rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
  exact finish q _ (stored q hq)

end EnrichedExecution
end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedOuter
section
/-! # Iterating the site-to-site frame on its complete stored rows

The physical state at each outer node retains its valued network, integral
routes, sparse row names and all bits returned by the preceding frame. The
next epoch runs on precisely these children. Its dependent local index is
the inner program's native joint histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Number of whole site packs entering one epoch. -/
abbrev fan := S.fanIn^S.rounds

/-- Outer congruence depth after the specified number of epochs. -/
def depth (start t : ℕ) := start-S.drop*t

/-- Output level parameter for the epoch above the children at stage t. -/
def offset (start t : ℕ) := depth S start (t+1)-1

/-- Both boundary levels agree exactly with the prescribed outer depths. -/
theorem levels {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.floor ≤ offset S start t ∧ offset S start t+1 = depth S start (t+1) ∧
      S.high (offset S start t) = depth S start t := by
  have h := Nat.mul_le_mul_left S.drop (Nat.succ_le_of_lt ht)
  simp only [offset,depth,SiteSchedule.high,Nat.mul_succ] at *
  omega

/-- Actual physical boundary state, including the slots occupied by zero-width
cables and the entire assigned pin vector consumed by the next epoch. -/
structure State (start : ℕ) (P : Type) (bits : P → ℕ) (shape : ℕ → Shape) (W : ℕ → Type) (t : ℕ) where
  /-- Valued network on the true nested ports. -/
  pack : Pack D (Port (fan S) P t) (width bits (fan S) t) K
  /-- Integral site routing at its outer congruence level. -/
  route : SiteRoutes pack (Cube D) (depth S start t) S.budget
  /-- Stable occupied rows in the allocated rectangle. -/
  rows : Rows (shape t) pack.layout
  /-- Endpoint of the dummy loop used at a vacant cable row. -/
  dummy : Fin (shape t).edges → pack.layout.Site
  /-- All bits of the assigned outer frame. -/
  words : W t → Bool

variable {S} {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    {good : ∀ t, State S start P bits shape W t → Prop}

/-- Only physical rows satisfying the incoming invariant are used as children. -/
abbrev Admissible (good : ∀ t, State S start P bits shape W t → Prop) (t : ℕ) := {s // good t s}

variable (deep : S.floor+1+S.drop*T ≤ start)

/-- The actual child routes transported to the starting level of this inner program. -/
noncomputable def routes {t : ℕ} (ht : t<T) (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :=
  reindexRoutes (levels S deep ht).2.2.symm (c i).val.route

/-- Count pins for one inner round inside this outer epoch. -/
abbrev Count (S : SiteSchedule e) (start t : ℕ) (w : ℕ → ℕ) :=
  Physical.Pin (Cube D) (fun i => (S.source.pattern i).bins.Bin) (S.level (offset S start t)) e.count w

/-- Input assignment at the single public subdivision frame. -/
def childWords {t : ℕ} (c : Fin (fan S) → Admissible good t) : Fin (fan S) × W t → Bool :=
  fun a => (c a.1).val.words a.2

variable [∀ j, Fintype (W j)]

/-- A uniform inner program and its physical frames at this level. Every
child tuple uses the same circuits, with its own actual input assignments. -/
structure Epoch {t : ℕ} (ht : t<T) (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → Type) [∀ j, Fintype (V j)] (w : ℕ → ℕ) where
  /-- Complete admissible states used inside this epoch. -/
  Inner : ℕ → Type u
  /-- Actual placement of each complete state. -/
  view : S.GeometricView (offset S start t) (Port (fan S) P t) (width bits (fan S) t) Inner
  /-- Program installed on these states. -/
  F : S.EnrichedProgram (offset S start t) view
  /-- The destination cable numbering and dense saved state for each inner-round histogram. -/
  saveNames : F.SaveNames
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  room : F.Fits w
  /-- All assigned bits of each stored state. -/
  pins : ∀ j, Inner j → V j → Bool
  /-- Public input subdivision, actual inner stages, and terminal placement. -/
  pre : Frame (Fin (fan S) × W t) (Fin (fan S) × V 0)
  /-- Inner-round circuits that read count pins and advance the stored state words. -/
  step : Steps S.fanIn S.rounds V (Count S start t w)
  /-- Terminal frame computing the next outer words from the original children and the final inner state. -/
  post : Frame ((Fin (fan S) × W t) ⊕ V S.rounds) (W (t+1))
  checked : LocalCorrect (F.codec room) (fun j z a => z = pins j a) step
  /-- Native enriched physical run on the supplied child packs and routes. -/
  run : ∀ c : Fin (fan S) → Admissible good t,
    SiteSchedule.EnrichedExecution F (fun i => (c i).val.pack) (routes deep ht c)
  initial : ∀ c i, (fun j => pre.eval (childWords c) (i,j)) = pins 0 ((run c).flat i)
  /-- Stable row names of each final routed histogram. -/
  rows : ∀ c (q : F.Hist (run c).flat),
    Rows (shape (t+1)) (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout
  /-- Actual dummy loop endpoint carried by each vacant row. -/
  dummy : ∀ c (q : F.Hist (run c).flat),
    Fin (shape (t+1)).edges → (flattenPack S.rounds (F.terminal (run c).flat q).pack).layout.Site
  /-- The returned physical pack, names and computed pin vector meet the
  next stage's input invariant on this exact histogram. -/
  closed : ∀ c (q : F.Hist (run c).flat), good (t+1)
    ⟨flattenPack S.rounds (F.terminal (run c).flat q).pack,
      reindexRoutes (levels S deep ht).2.1 ((run c).output.out q).routes.flatten,
      rows c q,dummy c q,post.eval (Sum.elim (childWords c) (pins S.rounds ((run c).root q)))⟩

namespace Epoch

variable {deep} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch deep ht good V w) (c : Fin (fan S) → Admissible good t)

/-- The true stored successor, including every assigned post-frame output bit. -/
noncomputable def term (q : E.F.Hist (E.run c).flat) : Admissible good (t+1) :=
  ⟨_,E.closed c q⟩

/-- Every complete inner histogram appears once with its actual routed pack. -/
noncomputable def choice : ProfileSum (Admissible good (t+1)) :=
  ⟨E.F.Hist (E.run c).flat,inferInstance,E.term c⟩

/-- The local tensor equality uses the very native histogram index of the circuit. -/
theorem epochTensor (x : Ports (width bits (fan S) (t+1))) :
    (parallelPacks (fun i => (c i).val.pack)).tensor x =
      ∑ q : E.F.Hist (E.run c).flat, ((E.term c q).val.pack).tensor x := by
  have h := (E.run c).output.tensor x
  rwa [funext (E.run c).originalPack] at h

set_option maxHeartbeats 1400000 in
/-- Equation (6.1) for each actual returned routed branch on these children. -/
theorem epochBound (q : E.F.Hist (E.run c).flat) :
    (E.term c q).val.route.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (c i).val.route.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (depth S start t+1)) := by
  have h := (E.run c).output.bound q
  rw [funext (E.run c).originalPotential] at h
  have left := reindexRoutes_potential (levels S deep ht).2.1 ((E.run c).output.out q).routes.flatten S.weight
  have inputs : (fun i => (routes deep ht c i).potential S.weight) =
      (fun i => (c i).val.route.potential S.weight) :=
    funext fun i => reindexRoutes_potential (levels S deep ht).2.2.symm _ _
  rw [inputs,(levels S deep ht).2.2] at h
  have heq : (E.term c q).val.route.potential S.weight = ((E.run c).output.out q).routes.potential S.weight :=
    left.trans (((E.run c).output.out q).routes.flatten_potential S.weight)
  rw [heq]
  exact h

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedMachine
section
/-! # Exact profile transcripts of repeated enriched site epochs

Every node runs the fixed circuit for its outer level on the actual arrays
of its children. Accepted words name precisely the dependent histories of
this machine and preserve its complete returned state, including padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] (deep : S.floor+1+S.drop*T ≤ start)
    (good : ∀ t, State S start P bits shape W t → Prop)
    (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)] (w : ℕ → ℕ → ℕ)

/-- The fixed public node program and its compiled physical frames at each
active outer depth, before the child states or their histograms are chosen. -/
abbrev Machine := ∀ t (ht : t<T), Epoch deep ht good (V t) (w t)

namespace Machine

variable {deep good V w} (M : Machine deep good V w)

/-- The exact native finite branching system, including the actual returned arrays. -/
noncomputable def system : System (fan S) T (Admissible good) :=
  ⟨fun t ht c => (M t ht).choice c⟩

/-- The same choice as an epoch family for the repeated physical pack history. -/
noncomputable def epoch (t : ℕ) (c : Fin (fan S) → Admissible good t) : ProfileSum (Admissible good (t+1)) :=
  if ht : t<T then (M t ht).choice c else ⟨Empty,inferInstance,Empty.elim⟩

/-- The two outer-history presentations use the same native local enumeration. -/
theorem system_eq : M.system = outerSystem T M.epoch := by
  unfold system outerSystem
  congr 1
  funext t ht c
  rw [epoch,dite_eq_left ht]

/-- Fixed guess pins of one full inner count tree at each outer node. -/
abbrev Guess (S : SiteSchedule e) (start : ℕ) (w : ℕ → ℕ → ℕ) (t : ℕ) :=
  Slot S.fanIn (Count S start t (w t)) S.rounds

/-- Encode each native outer choice by the canonical inner histogram count fields. -/
noncomputable def codec : Codec M.system (Guess S start w) where
  word t ht c := ((M t ht).run c).word (M t ht).room
  injective t ht c := ((M t ht).run c).word_injective (M t ht).room

/-- One copy of each level's actual subdivision, inner traversal and terminal placement. -/
noncomputable def steps : Steps (fan S) T W (Guess S start w) :=
  fun t ht => wrappedEpoch (M t ht).pre (M t ht).step (M t ht).post

/-- Every represented outer state carries exactly the complete bit vector produced at that node. -/
def represents : Represents (Admissible good) W := fun _ z a => z = a.val.words

/-- Each accepted outer word returns the actual post-frame assignment on the
enriched terminal state of that same physical branch. -/
theorem correct : LocalCorrect (A := Admissible good) (W := W) (G := Guess S start w)
    (k := fan S) (b := T) (S := M.system) M.codec (represents (good := good)) M.steps := by
  constructor
  · intro t ht c y g hy
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inr ()) = true ↔
      ∃ q, g = (E.run c).word E.room q
    rw [wrappedEpoch_flag]
    exact (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).1
  · intro t ht c y g q hy hg
    have h : y = fun i => (c i).val.words := funext hy
    subst y
    let E := M t ht
    change g = (E.run c).word E.room q at hg
    change (fun j => (wrappedEpoch E.pre E.step E.post).eval (Sum.elim (childWords c) g) (.inl j)) =
      E.post.eval (Sum.elim (childWords c) (E.pins S.rounds ((E.run c).root q)))
    have hroot := (flatEpoch_correct (G := Count S start t (w t)) (W := V t) (E.F.codec E.room)
      (fun j z a => z = E.pins j a) E.step E.checked (E.run c).flat
      (fun i j => E.pre.eval (childWords c) (i,j)) (E.initial c) g).2 q hg
    exact (wrappedEpoch_state E.pre E.step E.post (childWords c) g).trans
      (congrArg (fun z => E.post.eval (Sum.elim (childWords c) z)) hroot)

/-- The checked native choice system preserves every external tensor entry at each level. -/
theorem exact : M.system.Exact (fun _ a => a.val.pack) :=
  fun t ht c x => (M t ht).epochTensor c x

/-- All genuine profiles on arbitrary inputs reproduce their full parallel
tensor, flattened back onto the row-major exterior port names. -/
theorem flat_tensor (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admissible good 0)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun i => (flat i).val.pack)).tensor x =
      ∑ q, (flattenPack n ((state (S := M.system) n hn (leavesEquiv (fan S) _ n flat) q).val.pack)).tensor x :=
  M.system.tensor_flatHistories (fun _ a => a.val.pack) M.exact n hn flat x

omit [Fintype P] [∀ t, Fintype (W t)] in
private theorem flat_repeat (a : Admissible good 0) (n : ℕ) :
    leavesEquiv (fan S) _ n (fun _ => a) = repeatLeaf (fan S) a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public packing history on repeated bottom inputs has the same physical
tensor sum on its exact native terminals, with every branch multiplicity. -/
theorem repeated_tensor (bottom : Admissible good 0) (n : ℕ) (hn : n ≤ T)
    (x : Ports (fun z : Fin ((fan S)^n) × P => bits z.2)) :
    (parallelPacks (fun _ : Fin ((fan S)^n) => bottom.val.pack)).tensor x =
      ∑ q, (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x := by
  have h := M.flat_tensor n hn (fun _ => bottom) x
  rw [flat_repeat bottom n,M.system_eq] at h
  let E := outerEquiv bottom M.epoch n hn
  let f (q : (packHistory bottom M.epoch n).Index) :=
    (flattenPack n ((packHistory bottom M.epoch n).term q).val.pack).tensor x
  apply h.trans
  exact (Finset.sum_congr rfl (fun q _ => congrArg (fun a : Admissible good n => (flattenPack n a.val.pack).tensor x)
    (outerEquiv_state bottom M.epoch n hn q).symm)).trans (E.sum_comp f)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedBits
section
/-! # Chronological words of the native enriched pack history

Each outer history stores the ordered tuple of child choices and an inner
histogram for those exact children. Concatenating their words in circuit slot
order recovers every choice, including choices with equal terminal states.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP.VerifierNetwork Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine deep good V w)

/-- The true inner count word on the active branch of the public outer epoch. -/
noncomputable def epochBits {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    (M.epoch n c).Index → Guess S start w n → Bool :=
  let same : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  ((M n hn).run c).word (M n hn).room ∘ Equiv.cast (congrArg ProfileSum.Index same)

theorem epochBits_injective {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n) :
    Function.Injective (M.epochBits hn c) := by
  unfold epochBits
  exact ((M n hn).run c).word_injective (M n hn).room |>.comp (Equiv.cast _).injective

variable (bottom : Admissible good 0)

/-- The joint guess assignment in tree order for the actual pack-history index. -/
noncomputable def packBits :
    (n : ℕ) → n ≤ T → (packHistory bottom M.epoch n).Index → Slot (fan S) (Guess S start w) n → Bool
  | 0, _, _, z => z.elim
  | n+1, hn, q, .inl (i,z) => packBits n (Nat.le_of_succ_le hn) (q.1 i) z
  | n+1, hn, q, .inr z => M.epochBits (Nat.lt_of_succ_le hn)
      (fun i => (packHistory bottom M.epoch n).term (q.1 i)) q.2 z

theorem packBits_injective (n : ℕ) (hn : n ≤ T) : Function.Injective (M.packBits bottom n hn) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c = d := funext fun i =>
      ih (Nat.le_of_succ_le hn) (funext fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := M.epochBits_injective hn (fun i => (packHistory bottom M.epoch n).term (c i))
      (a₁ := u) (a₂ := v) (funext fun j => congrFun eq (.inr j))
    subst v
    rfl

private theorem term_cast {A : Type*} {p q : ProfileSum A} (h : p = q) (i : p.Index) :
    q.term (Equiv.cast (congrArg ProfileSum.Index h) i) = p.term i := by cases h; rfl

/-- Checking the native transcript accepts and reconstructs the state of the
same history at every subtree. -/
theorem packBits_correct {X : Type*} [Fintype X] (f : Frame X (W 0)) (x : X → Bool)
    (initial : f.eval x = bottom.val.words) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    flag M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) = true ∧
    output M.steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q) =
      ((packHistory bottom M.epoch n).term q).val.words := by
  induction n with
  | zero => exact ⟨flag_zero M.steps f x _, (output_zero M.steps f x _).trans initial⟩
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let y (i : Fin (fan S)) := output M.steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have reps (i) : represents (good := good) n (y i) (c i) := (ih h.le (q.1 i)).2
    have same : M.epoch n c = (M n h).choice c := dite_eq_left h
    let j := Equiv.cast (congrArg ProfileSum.Index same) q.2
    have root := (M.correct.valid n h c y (M.epochBits h c q.2) reps).mpr ⟨j,rfl⟩
    have next := M.correct.next n h c y (M.epochBits h c q.2) j reps rfl
    refine ⟨(flag_succ M.steps n hn _ x _).mpr ⟨fun i => (ih h.le (q.1 i)).1,root⟩,?_⟩
    exact (funext (output_succ M.steps n hn _ x _)).trans
      (next.trans (congrArg (fun a : Admissible good (n+1) => a.val.words) (term_cast same q.2)))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedProfile
section
/-! # Native profile codes for the calibrated enriched pack-history machine

The actual machine already stores the admissibility proof in every boundary state. Its
concrete chronological choice codes give the native validator all original dependent
histories and all terminal words, including zero-width rows and integral route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem transfer_correct {k t : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    {s p : System k t A} (h : s = p) (codec : Codec s G) (rep : Represents A W) (steps : Steps k t W G)
    (proof : LocalCorrect codec rep steps) : LocalCorrect (h ▸ codec) rep steps := by cases h; exact proof

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

/-- Every state of the calibrated machine already carries its boundary certificate. -/
theorem closed : Capacity.Closed (outerSystem T M.epoch) (fun _ _ => True) := fun _ _ _ _ _ => trivial

/-- The machine's local count-word table in the repeated-pack presentation. -/
noncomputable def outerCodec : Codec (outerSystem T M.epoch) (Guess S start w) := M.system_eq ▸ M.codec

/-- Restriction to the certified native states keeps the original histogram index and its word. -/
noncomputable def profileCodec : Codec (Capacity.restrict (outerSystem T M.epoch) (fun _ _ => True) M.closed)
    (Guess S start w) where
  word j hj c := M.outerCodec.word j hj (fun i => (c i).val)
  injective j hj c := M.outerCodec.injective j hj (fun i => (c i).val)

/-- Each compiled local guard and all output bits have their actual machine semantics.
This discharges the verifier premise of the signed and finite physical profile entry points. -/
theorem profileCorrect : LocalCorrect M.profileCodec (fun j z a => represents (good := good) j z a.val) M.steps := by
  have h := transfer_correct M.system_eq M.codec (represents (good := good)) M.steps M.correct
  constructor
  · exact fun j hj c y g hy => h.valid j hj (fun i => (c i).val) y g hy
  · exact fun j hj c y g q hy eq => h.next j hj (fun i => (c i).val) y g q hy eq

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- The forward map writes the actual chronological bits. The bounded verifier
gives the cardinality of its accepted bank, so injectivity of those concrete
words makes the encoding onto as well. -/
private noncomputable def checkedBits : (packHistory leaf M.epoch T).Index ≃
    {g : Slot (fan S) (Guess S start w) T → Bool //
      flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true} := by
  let write := fun q : (packHistory leaf M.epoch T).Index =>
    (⟨M.packBits leaf T le_rfl q, (M.packBits_correct leaf bottom x initial T le_rfl q).1⟩ :
      {g // flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true})
  apply Equiv.ofBijective write
  exact (Fintype.bijective_iff_injective_and_card write).mpr
    ⟨fun _ _ eq => M.packBits_injective leaf T le_rfl (congrArg Subtype.val eq),
      Fintype.card_congr (acceptedOuterBounded M.epoch (fun _ _ => True) M.closed ⟨leaf,trivial⟩
        M.profileCodec (represents (good := good)) M.steps M.profileCorrect bottom x initial)⟩

/-- The finite reserved profile word of each original history of the actual calibrated epochs. -/
noncomputable def nativeCode : (packHistory leaf M.epoch T).Index ≃
    {profile : Fin reserve → Bool // validProfile (broadcastOrder (fan S) widths order T) fits
      (fun q => (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)).eval (Sum.elim x q) (.inr ()) = true) profile} :=
  acceptedBroadcastOfEquiv _ fits _ (M.checkedBits leaf bottom x initial)

/-- Reading the active positions restores every child transcript and local
histogram of the original history, in their circuit slot order. -/
theorem nativeCode_readProfile (q : (packHistory leaf M.epoch T).Index) :
    readProfile (broadcastOrder (fan S) widths order T) fits
      (M.nativeCode leaf bottom x initial widths order fits q).val = M.packBits leaf T le_rfl q :=
  readProfile_of_broadcast _ fits _ (M.checkedBits leaf bottom x initial) q

/-- Decoding the broadcast for this actual pack history yields all of its
stored terminal words, including the physical row and route arrays. -/
theorem nativeCode_state (q : (packHistory leaf M.epoch T).Index) :
    output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x
      (readProfile (broadcastOrder (fan S) widths order T) fits
        (M.nativeCode leaf bottom x initial widths order fits q).val) =
      ((packHistory leaf M.epoch T).term q).val.words := by
  rw [M.nativeCode_readProfile]
  exact (M.packBits_correct leaf bottom x initial T le_rfl q).2

/-- A word is valid precisely when one native history writes it. -/
theorem nativeCode_valid (profile : Fin reserve → Bool) :
    validProfile (broadcastOrder (fan S) widths order T) fits
      (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile ↔
      ∃! q, (M.nativeCode leaf bottom x initial widths order fits q).val = profile := by
  let code := M.nativeCode leaf bottom x initial widths order fits
  constructor
  · intro h
    have eq := congrArg Subtype.val (code.apply_symm_apply ⟨profile,h⟩)
    exact ⟨code.symm ⟨profile,h⟩,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  · rintro ⟨q,h,_⟩
    exact h ▸ (code q).property

/-- The physical geometry frame on a history's word reads its exact terminal
state, with the full reserved word retained on the public pins. -/
theorem nativeCode_emittedWords (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    {q : (packHistory leaf M.epoch T).Index} {profile : Fin reserve → Bool}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T))
      (broadcastOrder (fan S) widths order T) fits emit x profile i =
    ParseBatchSort.value (fun j => emit.eval
      (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_state]

/-- The true calibrated machine, as seen by the returning signed or field profile prefix.
All row words are computed on the original history's exact terminal assignment. -/
theorem native_profile_outputs (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro history ord ok code paths
  refine ⟨paths.passes.trans (M.nativeCode_valid leaf bottom x initial widths order fits profile),fun q eq => ?_⟩
  have passed : ok := by dsimp only [ok]; rw [← eq]; exact (code q).property
  obtain ⟨E,eff⟩ := paths.outputs passed
  exact ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i =>
    ((eff g).2.2.2 i).trans (M.nativeCode_emittedWords leaf bottom x initial widths order fits emit eq i)⟩⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
section
/-! # Exact enriched pack histories in the copied physical common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity TeamContraction JointHeader
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)
    {X : Type*} [Fintype X] {reserve rw : ℕ}
    (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
    (initial : bottom.eval x = leaf.val.words)
    (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)

local notation "code" => M.nativeCode leaf bottom x initial widths order fits
local notation "ord" => broadcastOrder (fan S) widths order T
local notation "hist" => compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
local notation "valid" => validProfile ord fits (fun q => VerifierNetwork.Frame.eval hist (Sum.elim x q) (Sum.inr ()) = true)

/-- The sole original pack history matching a returning physical header, and
the exact complete terminal words reconstructed from its RAM addresses. -/
theorem decode_profile_RAM (mem : Memory rw) (base : ℕ) (passed : valid (profileRAM mem base)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    (∃! i, (code i).val = profileRAM mem base) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  intro q
  have eqv : code q = ⟨profileRAM mem base,passed⟩ := (code).apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => (code).injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := M.nativeCode_state leaf bottom x initial widths order fits q
  change output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (code q).val) = _ at state
  rwa [eqv] at state

/-- A canonical transmitted history is decoded back to itself after the real
positive-width header copy. The arbitrary declaration, claim and padding fields
are all outside the occupied profile addresses. -/
theorem copied_profile_RAM {R d base tallyBits extra : ℕ} {mem : Memory rw} (hw : 0<rw)
    (q : (packHistory leaf M.epoch T).Index) (decl : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt mem base (padded (evaluation (List.ofFn (code q).val ++ decl) tallyBits claims) extra)) :
    (∃ passed : valid (profileRAM mem base), (code).symm ⟨profileRAM mem base,passed⟩ = q) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  have h := profileRAM_eq_of_copy hw (code q).val decl claims copy
  have pass : valid (profileRAM mem base) := h ▸ (code q).property
  have back : (code).symm ⟨profileRAM mem base,pass⟩ = q :=
    (code).injective (((code).apply_symm_apply _).trans (Subtype.ext h))
  exact ⟨⟨pass,back⟩,back ▸ (M.decode_profile_RAM leaf bottom x initial widths order fits mem base pass).2⟩

/-- Every exported sparse geometry word uses the true terminal pin assignment
for the same decoded original history. The surrounding public pins are the
actual copied header, including its forced zero padding. -/
theorem emitted_profile_RAM {o b : ℕ} (mem : Memory rw) (base : ℕ)
    (passed : valid (profileRAM mem base)) (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    ∀ i, emittedWords hist ord fits emit x (profileRAM mem base) i =
      ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x (profileRAM mem base)) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro q i
  exact M.nativeCode_emittedWords leaf bottom x initial widths order fits emit
    (congrArg Subtype.val ((code).apply_symm_apply ⟨profileRAM mem base,passed⟩)) i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEnrichedHistoryDecay
section
/-! # Normalized physical width along the actual named execution

The true named child tuple determines the program's retained directories,
private metadata and public terminal motion. Each true profile obeys the
half-potential bound at the measured depths, so the same per-copy estimate
holds even if equal unlabelled packs carry different physical pin arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs Filter TeamScales Finset
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

private theorem volume_le {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t ≤ T) :
    CoverScale.sites (Cube D) (depth S start t) ≤ CoverScale.sites (Cube D) start := by
  have hmul := Nat.mul_le_mul_left S.drop ht
  let d := depth S start t
  have hd : 1 ≤ d := by dsimp [d,depth]; omega
  have hadd : d + S.drop*t = start := by dsimp [d,depth]; omega
  conv_rhs => rw [← hadd,CoverScale.sites_add _ hd]
  exact Nat.le_mul_of_pos_left _ (pow_pos (zero_lt_one.trans (CoverScale.one_lt_factor _)) _)

namespace Machine

variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)

set_option maxHeartbeats 1000000 in
/-- The normalized site potential of every returned named state after t
epochs. The geometric cost is evaluated on that state's actual physical
routes. -/
theorem normalizedPotential {b : ℕ} (hb : 0 < b) (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ((packHistory bottom M.epoch t).term q).val.route.potential S.weight / ((b:ℝ)*(fan S : ℝ)^t) ≤
      bottom.val.route.potential S.weight / b / 2^t + 2*(S.error*CoverScale.sites (Cube D) start) := by
  let I (t : ℕ) (s : Admissible good t) := s.val.route.potential S.weight
  have hk : 0 < fan S := pow_pos S.positiveFanIn _
  apply history_potential_bound bottom M.epoch hk hb I (mul_nonneg S.error_pos.le (Nat.cast_nonneg _)) _ t q
  intro n c
  by_cases hn : n<T
  · let E := M n hn
    rw [show M.epoch n c = E.choice c from dite_eq_left hn]
    intro j
    have h := E.epochBound c j
    have hden : (S.fanIn:ℝ)^S.rounds = (fan S : ℝ) := (Nat.cast_pow S.fanIn S.rounds).symm
    rw [hden] at h
    apply h.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ S.error_pos.le
    apply Nat.cast_le.mpr
    exact (card_eq_sites (Cube D) (depth S start n) _).le.trans (volume_le deep hn.le)
  · let Z : ProfileSum (Admissible good (n+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch n c = Z from dite_eq_right hn]
    exact fun j => Empty.elim j

end Machine

/-- Uniform exterior bound for every accepted enriched physical history.
The bottom-state coefficient and the schedule are chosen before the batch
size, the particular pin array and the adaptive geometric program. -/
theorem eventuallyNamedWidth {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/2) (uLog : ℕ) (S : SiteSchedule e) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
    ∀ {start b : ℕ}, 0 < b → (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ) →
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
      {deep : S.floor+1+S.drop*epochs τ n ≤ start} {good : ∀ t, State S start P bits shape W t → Prop}
      {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
      (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0),
      bottom.val.route.potential S.weight / b ≤ A*volume τ r n*(logWidth r n : ℝ)^uLog →
      ∀ q : (packHistory bottom M.epoch (epochs τ n)).Index,
        ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonlocalWidth /
          ((b : ℝ)*(fan S : ℝ)^epochs τ n) ≤ ε*exterior (τ/5) r n := by
  obtain ⟨ω,hω,decay⟩ := eventually_charged_width hτ hτ' uLog
  refine ⟨ω,hω,?_⟩
  intro A ε hA hε
  have hcoef : 0 ≤ A+2*S.error := by linarith [S.error_pos]
  filter_upwards [eventually_ge_atTop 1,decay (A+2*S.error) S.error ε hcoef S.error_pos.le hε] with n hn hd
  intro r hr hr' start b hb hv P _ bits shape W _ deep good V _ w M bottom hbot q
  let loss := S.error*r*(n : ℝ)^(9/10 : ℝ)
  let x := bottom.val.route.potential S.weight / b
  let f (t : ℕ) : ℝ := x/2^t + 2*loss
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hpower : r*(n : ℝ)^(9/10 : ℝ) ≤ volume τ r n*(logWidth r n : ℝ)^uLog := by
    apply le_trans _ (le_mul_of_one_le_right (show 0 ≤ volume τ r n by unfold volume; positivity)
      (one_le_pow₀ (by exact_mod_cast hL)))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (Nat.cast_nonneg _)
  have hf : f 0 ≤ (A+2*S.error)*volume τ r n*(logWidth r n : ℝ)^uLog := by
    have h := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 2*S.error by linarith [S.error_pos])
    dsimp [f,loss,x]
    simp only [pow_zero,div_one]
    linarith only [hbot,h]
  have hs (j : ℕ) (_ : j < epochs τ n) : f (j+1) ≤ f j / 2 + S.error*r*(n : ℝ)^(9/10 : ℝ) := by
    apply le_of_eq
    dsimp [f,loss]; rw [pow_succ]; ring
  have hh := hd r hr hr' f hf hs
  have hbnd := M.normalizedPotential bottom hb _ q
  apply le_trans _ hh
  apply le_trans _ (hbnd.trans _)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (mul_nonneg S.weight_pos.le
      ((packHistory bottom M.epoch (epochs τ n)).term q).val.route.nonneg_width_concentration.2)
  · apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [loss,mul_assoc] using mul_le_mul_of_nonneg_left hv S.error_pos.le

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryProjectedProfile
section
/-! # Original profile codes and augmented physical outputs on every shared input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W A : ℕ → Type}
    [∀ t, Fintype (W t)] [∀ t, Fintype (A t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- Equality of the two physical guard predicates, including the canonical padding test. -/
theorem projected_profile_valid (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) (profile : Fin reserve → Bool) :
    let ord := broadcastOrder (fan S) widths order T
    validProfile ord fits (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile ↔
      validProfile ord fits (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile := by
  intro ord
  apply and_congr _ Iff.rfl
  exact iff_of_eq (congrArg (· = true)
    (project.repeatLeaf T le_rfl front bottom x x front_eq (readProfile ord fits profile)).2)

/-- The original chronological bit code enumerates all physically accepted
augmented profiles, with exactly the same reserved word. -/
noncomputable def projectedNativeCode (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x) :
    (packHistory leaf M.epoch T).Index ≃ {profile : Fin reserve → Bool //
      validProfile (broadcastOrder (fan S) widths order T) fits
        (fun g => flag aug T le_rfl (repeatLeaf (fan S) front T) x g = true) profile} :=
  (M.nativeCode leaf bottom x initial widths order fits).trans
    (Equiv.subtypeEquivRight fun profile =>
      (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).symm)

/-- Reserve decoding followed by the actual augmented circuit gives the field
array emitted on the original choice tuple. -/
theorem projected_emittedWords (aug : Steps (fan S) T A (Guess S start w)) (front : VerifierNetwork.Frame X (A 0))
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    {profile : Fin reserve → Bool} {q : (packHistory leaf M.epoch T).Index}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile aug T le_rfl (repeatLeaf (fan S) front T)) (broadcastOrder (fan S) widths order T)
      fits emit x profile i = ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x profile)
        (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output aug T le_rfl (repeatLeaf (fan S) front T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_readProfile]

/-- The complete augmented profile program accepts precisely the original codes,
including the test on unused profile slots. It emits its own extra terminal
fields on the same chronological choices, with all true pin traces and costs. -/
theorem projected_native_profile_outputs (pick : ∀ j, W j → A j) (aug : Steps (fan S) T A (Guess S start w))
    (project : StepsProject pick aug M.steps) (front : VerifierNetwork.Frame X (A 0))
    (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ A T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile aug T le_rfl (repeatLeaf (fan S) front T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) (output aug T le_rfl (repeatLeaf (fan S) front T) x (M.packBits leaf T le_rfl q))) (i,j)) := by
  intro history ord ok code paths
  have valid : ok ↔ ∃! q, (code q).val = profile := by
    exact (M.projected_profile_valid bottom x widths order fits pick aug project front front_eq profile).trans
      (M.nativeCode_valid leaf bottom x initial widths order fits profile)
  refine ⟨paths.passes.trans valid,fun q eq => ?_⟩
  have accepted : ok := valid.mpr ⟨q,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  obtain ⟨E,eff⟩ := paths.outputs accepted
  refine ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i => ?_⟩⟩
  exact ((eff g).2.2.2 i).trans (M.projected_emittedWords leaf bottom x initial widths order fits aug front emit eq i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved
section
/-! # Decoding the augmented public program on an arbitrary shared-header exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open private PinClear.read from OAI.Fused.B0325
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {level rounds : ℕ}
    {PortName X : Type} [Fintype PortName] [Fintype X] {bits : PortName → ℕ} {shape : ℕ → Shape}
    {PinsW : ℕ → Type} [∀ j, Fintype (PinsW j)] {deep : sched.floor+1+sched.drop*rounds ≤ level}
    {good : ∀ j, EnrichedOuter.State sched level PortName bits shape PinsW j → Prop}
    {InnerW : ℕ → ℕ → Type} [∀ j i, Fintype (InnerW j i)] {ww : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine deep good InnerW ww)
    (leaf : Admissible good 0) (bottom : Frame X (PinsW 0)) (x : X → Bool) (input : bottom.eval x = leaf.val.words)
    {reserve o b : ℕ} (widths : ℕ → ℕ) (order : ∀ j, EnrichedOuter.Machine.Guess sched level ww j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    {A : ℕ → Type} [∀ j, Fintype (A j)] (pick : ∀ j, PinsW j → A j)
    (aug : Steps (fan sched) rounds A (EnrichedOuter.Machine.Guess sched level ww))
    (project : StepsProject pick aug M.steps)
    (front : Frame X (A 0)) (front_eq : front.eval x ∘ pick 0 = bottom.eval x)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ A rounds) (Fin o × Fin b))
variable (D : Packing.Directory.Layout)
local notation "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) front rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation "nativeCode" => M.nativeCode leaf bottom x input widths order fits
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

include project front_eq in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.projected_profile_startupReservedCommonWith
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) front rounds) x (M.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B p pub G exterior F f initial returned time dest
  have program := reader.profile_startupReservedCommonWith (gap := 7*D.candidates) physical P S fit valuation entry totals old L history
    slots fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits
  obtain ⟨accept,outputs⟩ := M.projected_native_profile_outputs leaf bottom x input widths order fits pick aug project front front_eq emit word
    (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial time dest program
  refine ⟨accept,fun q eqn => ?_⟩
  obtain ⟨E,hE⟩ := outputs q eqn
  refine ⟨E,fun guess => ?_⟩
  obtain ⟨bitsEq,ticks,sign,post,rows⟩ := hE guess
  obtain ⟨tr,z,saved,run,bootState,memEq⟩ := post
  have original := reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := (arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p).2.2
  rw [← original] at clear
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear
  have before : f.dst+(hdr).length ≤ (arena).next := by
    rw [length]
    change (arena).broadcastBase+L.header ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have copy : JointHeader.FlatAt (E guess).val.2.2 f.dst hdr := fun i =>
    (memEq (f.dst+i.val) (by have h := i.isLt; omega)).trans
      ((PinClear.read chdr (Pins.extendGuess guess) saved i.val i.isLt).trans (bootState.header i))
  have hw : 0<W := by
    have ceiling : (arena).next < 2^W := by
      apply lt_of_le_of_lt _ endFits
      unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
      omega
    have one : 1 ≤ (arena).next := by rw [StartupArena.next_eq]; omega
    by_contra! h
    have power := one.trans_lt ceiling
    rw [Nat.eq_zero_of_le_zero h] at power
    omega
  have copyQ := copy
  rw [← eqn] at copyQ
  have decoded := M.copied_profile_RAM leaf bottom x input widths order fits hw q decl claims copyQ
  exact ⟨bitsEq,ticks,sign,⟨tr,z,saved,run,bootState,memEq⟩,copy,decoded.1,rows⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEnriched
section
/-! # Original vertex addresses on enriched public histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round CellEntries PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- The saved cable numbering gives the actual layout isomorphism of each
branch, even when the state keeps additional data beyond its placed pack. -/
noncomputable def namesStorage {k b : ℕ} {I : Type} [Fintype I] {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames) :
    DenseReplay.Saved F := fun i c q => by
  rw [names.stored i c q]
  exact Storage.dense _ (names.number i c q)

variable {d : ℕ} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
    {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → A 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    (originalPack : ∀ i, (initial i).pack = input i)

/-- Installation sends an original host to its old endpoint in the
particular routed equality subdivision chosen for this public input. -/
noncomputable def enrichedInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (view 0 (flat i)).pack.layout := by
  let data := initial i
  let original := Retains.ofEq (congrArg Pack.layout (originalPack i).symm)
  let installed := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans installed)

/-- The address of each original host in the stored output of this
particular enriched histogram, including its true leaf subdivision. -/
noncomputable def enrichedHistoryHosts (names : F.SaveNames) (q : F.Hist flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal flat q).pack).layout :=
  (Retains.parallel (enrichedInstalledHosts flat initial originalPack)).trans
    (normalizedHosts F (namesStorage F names) flat q)

variable [Fintype P] {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}

/-- Original addresses on the output returned for the given native index,
with the initial layout and leaf names read from this execution itself. -/
noncomputable def enrichedEpochHosts {F : S.EnrichedProgram d view}
    (run : SiteSchedule.EnrichedExecution F input route) (names : F.SaveNames) (q : F.Hist run.flat) :
    Retains (parallelPacks input).layout (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  enrichedHistoryHosts F run.flat run.initialSites run.originalPack names q

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedOuter
section
/-! # Host ancestry on the complete assigned outer state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- The site injection on the actual outer node uses the branch index
of its inner program on the supplied complete child states. -/
noncomputable def enrichedStepHosts {n : ℕ} (hn : n<T) (child : Fin (fan S) → Admissible good n) :
    ∀ q : (M.epoch n child).Index, Retains (parallelPacks fun i => (child i).val.pack).layout
      ((M.epoch n child).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact enrichedEpochHosts ((M n hn).run child) (M n hn).saveNames

variable (bottom : Admissible good 0)

/-- Prefix the original host's address by its child number at each
active outer node and follow the particular inner histogram there. -/
noncomputable def enrichedNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (packHistory bottom M.epoch n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout
      ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := packHistory bottom M.epoch n
    let child := fun i : Fin (fan S) => H.term (q.1 i)
    exact (Retains.parallel fun i => enrichedNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (enrichedStepHosts M (Nat.lt_of_succ_le hn) child q.2)

/-- Original host addresses in the flattened physical terminal of the exact
assigned geometry history, in the public row-major order of the copies. -/
noncomputable def enrichedOuterHosts (q : (packHistory bottom M.epoch T).Index) :
    Retains (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout
      (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.val.pack) T (fun _ => ())).trans
    (enrichedNestedHosts M bottom T le_rfl q).flat

variable (q : (packHistory bottom M.epoch T).Index)

/-- Actual final cover tile reached by the host of an original bottom box. -/
noncomputable def enrichedOriginTile (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :=
  let state := ((packHistory bottom M.epoch T).term q).val
  reduceMove (depth S start T) (state.route.origin ((enrichedOuterHosts M bottom q).site ⟨i,v⟩))

/-- The original private host and the flattened external port of its copy
address the same tile of the returned route. -/
theorem enrichedOriginTile_attach (i : Fin ((fan S)^T)) (p : P) :
    let state := ((packHistory bottom M.epoch T).term q).val
    enrichedOriginTile M bottom q i (bottom.val.pack.layout.attach p) =
      reduceMove (depth S start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := enrichedOuterHosts M bottom q
  let state := ((packHistory bottom M.epoch T).term q).val
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
