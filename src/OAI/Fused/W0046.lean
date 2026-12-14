-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0012
import OAI.Fused.W0031
import OAI.Fused.W0033
import OAI.Fused.W0024
import OAI.Computability.BorderVNP.DiagonalFactoryReplay
import OAI.Computability.BorderVNP.PackedInheritedRoundValue
import OAI.Fused.B0358
import OAI.Fused.B0316

-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedOwnerReindex
section
/-! # Original ownership on the native report's reindexed cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {D C ne ne' np n d blocks K h : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')
    (port : P ↪ Fin np) (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "recv[" e "]" => receiver N cell e port dir old live gap bounds
local notation3 (prettyPrint := false) "width[" e "]" => fun i : Fin (rows N cell e port dir old live gap).length =>
  (rows N cell e port dir old live gap)[i.val].width

/-- Reindexing the padded cable rectangle preserves the whole greedy
allocation. Both the incoming volumes and their receiver indices change
together with the dependent row list. -/
theorem greedyOwner_cast_cables (R b s : ℕ) (label : Fin C → Label (n+1) d) :
    greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv[castEdge] width[castEdge] =
      greedyOwner R b s label recv[edge] width[edge] := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- Transport the actual recorded route and its host-table read together.
The new assignment has precisely the selectors of the original assignment. -/
theorem reindexIssuedOwner {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {registered native : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) registered}
    {Cell : Type*} {oldLabel label : Cell → Label (ar.n+1) ar.header.d} {word : Cell → ℕ}
    (owners : registered=native) (labels : oldLabel=label)
    (original : ObservedOwned ar decl group family registered raw q)
    (read : ∀ c, word c=(registered q.1 (oldLabel c (chosen ar.b ar.s q.1))).val) :
    ∃ assigned : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) native,
      assigned.1=q.1 ∧ ObservedOwned ar decl group family native raw assigned ∧
      ∀ c, word c=(native assigned.1 (label c (chosen ar.b ar.s assigned.1))).val := by
  subst native label
  exact ⟨q,rfl,original,read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportedFundedOwnership
section
/-! # The original and funded ownership reads on a single routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter
open _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- The registered packet's owner and the native owner use the same host
word on the actual selectors. The transported observation retains its
original team family, raw words, and assignment selectors. -/
theorem reportedFundedOwnership {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {semantic original funded : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) original}
    {selectors : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h}
    {Cell : Type*} {packetLabel originalLabel : Cell → Label (ar.n+1) ar.header.d}
    (registered : semantic=original) (placed : semantic=funded) (names : packetLabel=originalLabel)
    (observed : ObservedOwned ar decl group family original raw q) (same : q.1=selectors)
    (word : Cell → ℕ) (read : ∀ c, word c=(original q.1 (originalLabel c (chosen ar.b ar.s q.1))).val) :
    (∀ c, word c=(semantic selectors (packetLabel c (chosen ar.b ar.s selectors))).val) ∧
    ∃ issued : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) funded,
      issued.1=selectors ∧ ObservedOwned ar decl group family funded raw issued ∧
      ∀ c, word c=(funded issued.1 (packetLabel c (chosen ar.b ar.s issued.1))).val := by
  subst selectors semantic originalLabel
  exact ⟨read,reindexIssuedOwner placed rfl observed read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedOuterReplay
section
/-! # Tagged local replay on a full assigned outer geometry state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m exp start T t : ℕ} [NeZero D] {K E Team Param Gadget P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W V : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (V j)]
  {w : ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} {ht : t < T}
  (M : EnrichedOuter.Epoch.{u} deep ht good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Attach specialized factors to the very branch whose pin array, record directory
and histogram the installed public circuit returns. -/
noncomputable def emit (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (q : (M.choice c).Index) :
    Tracked (Port (fan S) Team (t+1)) Param Gadget exp ((M.choice c).term q).val.pack.layout := by
  letI : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.term (M.run c) M.saveNames y hy pos tags q

/-- The product identity for this genuine compiled epoch, on its complete input states
and the exact local output indices of the outer public system. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (t+1))) :
    (∏ i, ((tags i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((emit M y hy pos c tags q).valued values).tensor x := by
  let : Fintype (Port (fan S) P t) := portFintype
  exact EnrichedSiteReplay.sum_terms (M.run c) M.saveNames y hy pos tags values lookup x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTerminal
section
/-! # The complete cross-field tagged sum on the actual enriched geometry machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped BigOperators Classical BorderVNP.Epoch.Cube
open private move sum_move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate the nested row-major team labels in this public epoch. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

variable (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
  (pos : e.Entry → Gadget)

/-- Tag exactly the active full-state machine branches. The dormant levels use
the same empty choice type as the genuine physical geometry program. -/
noncomputable def advance (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
      (fun _ (a : Admissible good _) => a.val.pack.layout) M.epoch := by
  intro n c tagged
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  by_cases hn : n < T
  · exact move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged)
  · exact move (V := f) (dite_eq_right hn : M.epoch n c = _).symm (fun j : Empty => j.elim)

/-- Every active outer step expands the conditioned product on precisely its
actual attained inner program histograms and complete routed successor states. -/
theorem advance_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) (n : ℕ) (hn : n < T)
    (c : Fin (fan S) → Admissible good n)
    (tagged : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (x : Ports (width bits (fan S) (n+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance M y hy pos n c tagged q).valued values).tensor x := by
  let f := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let v := fun a (z : f a) => (z.valued values).tensor x
  refine (correct (M n hn) y hy pos values lookup c tagged x).trans ?_
  unfold advance
  rw [dite_eq_left hn]
  exact (sum_move (V := f) (dite_eq_left hn : M.epoch n c = _).symm (emit (M n hn) y hy pos c tagged) v).symm

variable [Fintype Hidden] (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The tagged terminal for an actual accepted sequence of public histograms
and independent private inputs in the row-major physical bundle order. -/
noncomputable def terminal (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    Tracked (Port (fan S) Team T) Param Gadget exp ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base (advance M y hy pos) T z q

/-- Sum of the actual returned conditioned tensors over the enriched geometry
histories and the hidden bundle assignments. The reference field and enriched
machine can be fixed before choosing the specialized field of this evaluation. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((fan S)^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal M y hy pos bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
    (advance M y hy pos) values T (advance_sum M y hy pos values lookup) T le_rfl x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedPowerHosts
section
/-! # Exact original host of a tracked power slot throughout normalized shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1200000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The finite team digits of the normalized power-slot owner. -/
local instance hostPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Original unary owner as a vertex of the nested disjoint union of the exact leaf packs. -/
noncomputable def originalPowerSite (leaf : A 0 → Pack D P bits K) :
    (n : ℕ) → (a : Leaves k (A 0) n) → Replay.Inputs (fun z => (leaf z).layout) Team Param Gadget exp n a →
      PowerSlot (Port k Team n) Param exp → (parallelLeaves leaf n a).layout.Site
  | 0, _, t, w => t.words.site w
  | n+1, a, t, w => ⟨w.1.1,originalPowerSite (leaf := leaf) n (a w.1.1) (t w.1.1) (w.1.2,w.2)⟩

private noncomputable abbrev leaf := fun z => (view 0 z).pack
private noncomputable abbrev net := fun n (z : A n) => (view n z).pack.layout

/-- The selected private tables, arbitrary specialization of the scalar IDs, dense input
order and dense output save all preserve the true original power-slot owner. -/
theorem replay_power_site (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (input : Replay.Inputs (net (view := view) 0) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (w : PowerSlot (Port k Team n) Param exp) :
    (Replay.publicReplay F.system (net (view := view)) (move F y hy pos save) n hn a input q).words.site w =
      (normalizedAncestry F save n hn a q).site (originalPowerSite (leaf (view := view)) n a input w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let c := fun j : Fin k => (F.system.layer n).state ((F.system.histories n h.le (a j)).term (q.1 j))
    let host := (normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2))
    exact congrArg (fun v => host.site ⟨w.1.1,v⟩) (ih h.le (a w.1.1) (input w.1.1) (q.1 w.1.1) (w.1.2,w.2))

omit [NeZero D] [Field K] in
/-- The nested original owner resolves to the correct flat leaf and its own private
power position, using the same row-major child digits as the physical outer ports. -/
theorem originalPowerSite_flat (leaf : A 0 → Pack D P bits K) (n : ℕ) (flat : Fin (k^n) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (leaf (flat j)).layout)
    (w : PowerSlot (Port k Team n) Param exp) :
    let z := portEquiv k Team n w.1
    originalNames leaf n flat (originalPowerSite leaf n (leavesEquiv k _ n flat)
      (Replay.flatInputs (fun a => (leaf a).layout) n flat input) w) =
      ⟨z.1,(input z.1).words.site (z.2,w.2)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let sub := fun j => flat (copyIndex k n (w.1.1,j))
    have h := ih sub (fun j => input (copyIndex k n (w.1.1,j))) (w.1.2,w.2)
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (sub j)).layout.Site =>
      (⟨copyIndex k n (w.1.1,z.1),z.2⟩ : (parallelPacks fun j => leaf (flat j)).layout.Site)) h

/-- Actual owner site of a power bit on a flattened, saved, publicly selected epoch. -/
theorem flat_power_site (flat : Fin (k^steps) → A 0)
    (input : ∀ j, Tracked Team Param Gadget exp (view 0 (flat j)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^steps) × Team) Param exp) :
    (Replay.publicFlat F.system (net (view := view)) (move F y hy pos save) steps le_rfl flat input q).words.site w =
      (normalizedHosts F save flat q).site ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ := by
  let src := leaf (view := view)
  let wn : PowerSlot (Port k Team steps) Param exp := ((portEquiv k Team steps).symm w.1,w.2)
  let nested := Replay.flatInputs (fun z => (src z).layout) steps flat input
  have hn := replay_power_site F y hy pos save steps le_rfl (leavesEquiv k _ steps flat) nested q wn
  refine hn.trans (congrArg (normalizedAncestry F save steps le_rfl (leavesEquiv k _ steps flat) q).site ?_)
  apply (originalNames src steps flat).eq_symm_apply.mpr
  have hh := originalPowerSite_flat src steps flat input wn
  exact hh.trans (congrArg (fun z : Fin (k^steps) × Team =>
    (⟨z.1,(input z.1).words.site (z.2,w.2)⟩ : (parallelPacks fun j => src (flat j)).layout.Site))
    ((portEquiv k Team steps).apply_symm_apply w.1))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedPowerRead
section
/-! # Reading an original unary bit through one actual sorted crossing step

The tagged output reads its old bands at their selected cut or hook, inverts the
source's dense cable order and selects the correct child. The input may come from
one particular endpoint of a routed packet. Only incidence words of the chosen
owner site enter the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical
set_option maxHeartbeats 1800000

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Complete edge and port words used to read one specified physical owner. -/
structure PowerInput (N : Network D P bits) where
  /-- The assigned cable lanes, used at the selected endpoint. -/
  edges : N.Assignment
  /-- The grouped exterior word at each attached port. -/
  ports : Ports bits

/-- Extend the supplied local words at a single host, including one word for each incident
loop. The extension is used solely to evaluate tables at this same host. -/
noncomputable def PowerInput.atHost (N : Network D P bits) (v : N.Site)
    (z : ∀ u : Incident N v, Fin (N.width u.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) : PowerInput N :=
  ⟨extendWires N v z,extendPorts N v x⟩

variable {Team Param Gadget : Type} [Fintype Team] [Fintype Param] {exp : ℕ}

/-- Evaluate one original binary power slot at its current physical owner. -/
noncomputable def Tracked.powerRead {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput N) : Bool :=
  N.read t.words.selected x.edges x.ports (t.words.site w) w

/-- The genuine path tally's endpoint-specific selected bit is exactly this local table read. -/
theorem Tracked.localUse_atHost {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N) :
    t.words.localUse z x w.1 w.2.1 w.2.2 =
      t.powerRead w (PowerInput.atHost N (t.words.site w) (z _) (x _)) := by
  rcases w with ⟨team,p,j⟩
  let v := t.words.site (team,p,j)
  have hz : (fun u : Incident N v => (PowerInput.atHost N v (z v) (x v)).edges u.val) = z v := by
    funext u k
    simp only [PowerInput.atHost,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached N v => (PowerInput.atHost N v (z v) (x v)).ports u.val) = x v := by
    funext u k
    simp only [PowerInput.atHost,extendPorts,dite_eq_left u.property]
  exact (congrFun (congrArg₂ (t.words.selected v) hz hx) (team,p,j)).symm

/-- Pull complete words back along the actual storage cable and port maps. -/
def Storage.powerInput {N M : Network D P bits} (store : Storage N M) (x : PowerInput M) : PowerInput N :=
  ⟨store.assignment x.edges,x.ports⟩

theorem Storage.powerRead {N M : Network D P bits} (store : Storage N M) (t : Tracked Team Param Gadget exp N)
    (w : PowerSlot Team Param exp) (x : PowerInput M) :
    (store.tracked t).powerRead w x = t.powerRead w (store.powerInput x) := by
  have h := store.read t.words.selected x.edges x.ports (store.site (t.words.site w))
  rw [store.site.symm_apply_apply] at h
  exact congrFun h w

namespace DenseReplay

variable {m k d d' : ℕ} [NeZero D] {I B K E : Type} [Fintype I] [Fintype B] [Field K] [Field E]
    {child : Fin k → PlacedPack D P bits K I d} (s : Stage m B d' child)
    (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (q : s.Index e)

/-- Original sorted input cable words at this chosen inherited site, reconstructed
from the actual cut, hook and residual positions of the selected histogram. -/
noncomputable def cutPowerInput (v : s.input.layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput s.input.layout :=
  ⟨extendWires s.input.layout v (oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v),x.ports⟩

/-- Undo the first dense save and take exactly the old cables and exterior ports of
the indicated child. -/
noncomputable def childPowerInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    PowerInput (child v.1).pack.layout :=
  let old := (Storage.dense (raw child).layout s.slot).powerInput (cutPowerInput s e q v x)
  ⟨fun z => old.edges ⟨v.1,z⟩,fun p => old.ports (v.1,p)⟩

/-- The bit read from the selected tagged stage equals the original child's bit on
its physically reassembled old endpoint, for either truth value. -/
theorem stage_power_read (w : PowerSlot (Fin k × Team) Param exp)
    (x : PowerInput (s.result e q).pack.layout) :
    (stageOutput s input e y hy pos q).powerRead w x =
      (input w.1.1).powerRead (w.1.2,w.2) (childPowerInput s e q ⟨w.1.1,(input w.1.1).words.site (w.1.2,w.2)⟩ x) := by
  let v := (ordered s input).words.site w
  let t := (ordered s input).words.selected
  let z := oldWireWords e s.input s.label s.perm s.orient (0,false) q x.edges v
  have hz : (fun u : Incident s.input.layout v => (cutPowerInput s e q v x).edges u.val) = z := by
    funext u j
    simp only [cutPowerInput,extendWires,dite_eq_left u.property,z]
  have h := sewn_table_read e s.input s.label s.perm s.orient (0,false) q t (fun _ _ _ _ => false) x.edges x.ports v
  refine (congrFun h w).trans ?_
  have orderedRead : (ordered s input).powerRead w (cutPowerInput s e q v x) =
      t v z (oldPortWords s.input x.ports v) w := congrArg (fun z' => t v z' (oldPortWords s.input x.ports v) w) hz
  refine orderedRead.symm.trans (((Storage.dense (raw child).layout s.slot).powerRead
    (merged input) w (cutPowerInput s e q v x)).trans ?_)
  simp only [merged,Tracked.powerRead,PowerWords.parallel,Network.read]
  rfl

end DenseReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterPowerHosts
section
/-! # Tracked unary owner addresses on the genuine enriched outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
open private sameStorage from OAI.Fused.B0300x5
open private move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

private theorem sameHost {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N = M) (v : N.Site) : (sameStorage h).site v = (Retains.ofEq h).site v := by subst M; rfl

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits naming the retained owner at an outer level. -/
noncomputable local instance outerHostPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Subdivision preserves each actual slot at the left-summand endpoint of its old host. -/
theorem installed_power_site (i : Fin (fan S)) (w : PowerSlot (Port (fan S) Team t) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (EnrichedSiteReplay.installed (M.run c) i (tags i)).words.site w =
      (enrichedInstalledHosts (M.run c).flat (M.run c).initialSites (M.run c).originalPack i).site ((tags i).words.site w) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) (run.initialSites i).realizes.symm
  exact (sameHost saved _).trans (congrArg (fun v => (Retains.ofEq saved).site (.inl v)) (sameHost orig _))

/-- The genuine flattened normalized epoch retains the correct original child and unary host. -/
theorem emit_power_site (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp) :
    let : Fintype (Port (fan S) P t) := portFintype
    (emit M y hy pos c tags q).words.site w =
      (enrichedEpochHosts (M.run c) M.saveNames q).site ⟨w.1.1,(tags w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  have h := DenseReplay.flat_power_site M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat
    (fun i => EnrichedSiteReplay.installed run i (tags i)) q w
  exact h.trans (congrArg (fun v => (normalizedHosts M.F (namesStorage M.F M.saveNames) run.flat q).site ⟨w.1.1,v⟩)
    (installed_power_site M c tags w.1.1 (w.1.2,w.2)))

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- Owner address of the actual outer transition, transported across its native branch index. -/
theorem advance_power_site (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (advance M y hy pos n c tag q).words.site w =
      (enrichedStepHosts M hn c q).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
  let : Fintype (Port (fan S) P n) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j)) (g : hosts z')
      (hf : ∀ j, (f j).words.site w = (g j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩) :
      ∀ j : z.Index, (move (V := state) he.symm f j).words.site w =
        ((Eq.mpr (congrArg hosts he) g) j).site ⟨w.1.1,(tag w.1.1).words.site (w.1.2,w.2)⟩ := by
    subst z'
    exact hf
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold advance
  rw [dite_eq_left hn]
  exact carry he (emit (M n hn) y hy pos c tag) (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun q => emit_power_site y hy pos (M n hn) c tag q w) q

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- The host of a power slot after every chosen outer epoch is the genuine retained
leaf host of the same hidden assignment and original parameter/bit. -/
theorem terminal_power_site (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).words.site w =
      (enrichedOuterHosts M bottom q).site ⟨idx.1,(base (z idx.1)).words.site (idx.2,w.2)⟩ := by
  let layout := fun (n : ℕ) (c : Admissible good n) => c.val.pack.layout
  let leaf := fun _ : Unit => bottom.val.pack
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term layout bottom M.epoch base (advance M y hy pos) n z' q').words.site w' =
        (enrichedNestedHosts M bottom n hn q').site ((originalNames leaf n (fun _ => ())).symm
          ⟨idx.1,(base (z' idx.1)).words.site (idx.2,w'.2)⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term layout bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      have hb := advance_power_site y hy pos M n h c tag q'.2 w'
      have hc := ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2)
      refine hb.trans ((congrArg (fun v => (enrichedStepHosts M h c q'.2).site ⟨w'.1.1,v⟩) hc).trans ?_)
      let orig := originalNames (k := fan S) leaf n (fun _ => ())
      let big := originalNames (k := fan S) leaf (n+1) (fun _ => ())
      let idx := portEquiv (fan S) Team n w'.1.2
      let v : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site :=
        ⟨idx.1,(base (sub w'.1.1 idx.1)).words.site (idx.2,w'.2)⟩
      let includeSite (z : (parallelPacks fun _ : Fin ((fan S)^n) => bottom.val.pack).layout.Site) :
          (parallelPacks fun _ : Fin ((fan S)^(n+1)) => bottom.val.pack).layout.Site :=
        ⟨copyIndex (fan S) n (w'.1.1,z.1),z.2⟩
      have he : big ⟨w'.1.1,orig.symm v⟩ = includeSite v := congrArg includeSite (orig.apply_symm_apply v)
      exact congrArg (enrichedNestedHosts M bottom (n+1) hn q').site (big.eq_symm_apply.mpr he)
  exact nested T le_rfl q z w

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedReplayRead
section
/-! # Reading a power slot of the original leaf through a complete normalized epoch

An arbitrary terminal assignment is pulled back along the selected history, using
the cable words at the chosen slot's actual owner. The same row-major leaf number
selects the input tag and the original team at every depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Shortening.Adaptive Packing PackedHistoryCircuit.Normalized Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget K E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field K] [Field E]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (save : Saved F)

/-- The nested team positions are the row-major batch digits. -/
local instance replayPowerTeams {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

private noncomputable abbrev replayNet := fun n (z : A n) => (view n z).pack.layout

/-- Read the original leaf's incident words using the actual selected histograms,
stable cable renumberings and chosen branch at each depth. -/
noncomputable def replayPowerInput :
    (n : ℕ) → (hn : n ≤ steps) → (a : Fin (k^n) → A 0) →
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) →
    (w : PowerSlot (Port k Team n) Param exp) →
    PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q))) →
      PowerInput (view 0 (a (portEquiv k Team n w.1).1)).pack.layout
  | 0, _, _, _, _, _, x => x
  | n+1, hn, a, t, q, w, x => by
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    exact replayPowerInput n h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2)
      (childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored)

/-- Each publicly selected stored summand reads the same bit as its original
leaf on its reconstructed input, including when the bit is zero. -/
theorem replay_power_read (n : ℕ) (hn : n ≤ steps) (a : Fin (k^n) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n a)).Index) (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (replayNet (view := view) n ((F.system.layer n).state
      ((F.system.histories n hn (leavesEquiv k _ n a)).term q)))) :
    let leaf := portEquiv k Team n w.1
    (Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save) n hn (leavesEquiv k _ n a)
      (Replay.flatInputs (replayNet (view := view) 0) n a t) q).powerRead w x =
      (t leaf.1).powerRead (leaf.2,w.2) (replayPowerInput F y hy pos save n hn a t q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,h⟩
    let sub := fun (j : Fin k) (z : Fin (k^n)) => a (copyIndex k n (j,z))
    let lower := fun (j : Fin k) (z : Fin (k^n)) => t (copyIndex k n (j,z))
    let H := fun j : Fin k => F.system.histories n h.le (leavesEquiv k _ n (sub j))
    let c := fun j : Fin k => (F.system.layer n).state ((H j).term (q.1 j))
    let tag := fun j : Fin k => Replay.publicReplay F.system (replayNet (view := view)) (move F y hy pos save)
      n h.le (leavesEquiv k _ n (sub j)) (Replay.flatInputs (replayNet (view := view) 0) n (sub j) (lower j)) (q.1 j)
    let child := w.1.1
    let v := (tag child).words.site (w.1.2,w.2)
    let restored := (save i c q.2).powerInput x
    let old := childPowerInput (F.stage i c) e q.2 ⟨child,v⟩ restored
    exact ((save i c q.2).powerRead (stageOutput (F.stage i c) tag e y hy pos q.2) w x).trans
      ((stage_power_read (F.stage i c) tag e y hy pos q.2 w restored).trans
        (ih h.le (sub child) (lower child) (q.1 child) (w.1.2,w.2) old))

/-- Reassemble the source words of a particular flattened batch/parameter/bit.
Only the external ports change when passing back to the nested terminal. -/
noncomputable def flatPowerInput (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) : PowerInput (view 0 (a w.1.1)).pack.layout :=
  let index := portEquiv k Team steps
  let z := replayPowerInput F y hy pos save steps le_rfl a t q (index.symm w.1,w.2)
    ⟨x.edges,nestedPorts bits k steps x.ports⟩
  Eq.mp (congrArg (fun j : Fin (k^steps) × Team => PowerInput (view 0 (a j.1)).pack.layout) (index.apply_symm_apply w.1)) z

/-- The public flattened epoch reads precisely the original input bit on the
actual words pulled back from its incident cables and exterior ports. -/
theorem flat_power_read (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (q : F.Hist a) (w : PowerSlot (Fin (k^steps) × Team) Param exp)
    (x : PowerInput (Replay.flatLayout steps (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))))) :
    (Replay.publicFlat F.system (replayNet (view := view)) (move F y hy pos save) steps le_rfl a t q).powerRead w x =
      (t w.1.1).powerRead (w.1.2,w.2) (flatPowerInput F y hy pos save a t q w x) := by
  let idx := portEquiv k Team steps
  let old := (idx.symm w.1,w.2)
  let input : PowerInput (replayNet (view := view) steps ((F.system.layer steps).state
      ((F.system.histories steps le_rfl (leavesEquiv k _ steps a)).term q))) := ⟨x.edges,nestedPorts bits k steps x.ports⟩
  have castRead (j j' : Fin (k^steps) × Team) (h : j = j') (z : PowerInput (view 0 (a j.1)).pack.layout) :
      (t j.1).powerRead (j.2,w.2) z =
      (t j'.1).powerRead (j'.2,w.2) (Eq.mp (congrArg (fun l : Fin (k^steps) × Team => PowerInput (view 0 (a l.1)).pack.layout) h) z) := by
    subst j'
    rfl
  exact (replay_power_read F y hy pos save steps le_rfl a t q old input).trans
    (castRead _ w.1 (idx.apply_symm_apply w.1) _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTrackedSubdivisionRead
section
/-! # Reading the retained power bit at its actual subdivision endpoint -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Packing.Inherited PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
open private sameStorage from OAI.Fused.B0300x5
attribute [local instance] portFintype
set_option maxHeartbeats 1300000

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N : Network D P bits}

/-- Read the first hop at the retained source, including loops, and the final hop
at the retained destination. Other edges do not enter the specified local table. -/
noncomputable def PowerInput.beforeSubdivision (route : Network.WireRoutes N) (v : N.Site)
    (x : PowerInput (N.subdivide route)) : PowerInput N :=
  ⟨fun e => if N.src e = v then x.edges ⟨e,0⟩ else x.edges ⟨e,Fin.last _⟩,x.ports⟩

/-- Subdivision reads the actual endpoint bit on either outcome of the chosen power slot. -/
theorem Tracked.subdivide_power_read (t : Tracked Team Param Gadget exp N) (route : Network.WireRoutes N)
    (w : PowerSlot Team Param exp) (x : PowerInput (N.subdivide route)) :
    (t.subdivide route).powerRead w x = t.powerRead w (x.beforeSubdivision route (t.words.site w)) := by
  let v := t.words.site w
  let edge := fun u : Incident N v => (x.beforeSubdivision route v).edges u.val
  let chosen := t.words.selected v edge (fun p => x.ports p.val) w
  have yes (b : Bool) : decide ((if b then (1 : ℕ) else 0) ≠ 0) = b := by cases b <;> rfl
  change decide ((if t.words.selected v _ (fun p => x.ports p.val) w then (1 : ℕ) else 0) ≠ 0) = chosen
  rw [yes]
  apply congrArg (fun a => t.words.selected v a (fun p => x.ports p.val) w)
  funext u
  by_cases h : N.src u.val = t.words.site w <;> simp [edge,PowerInput.beforeSubdivision,v,h] <;> rfl

namespace EnrichedSiteReplay

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P] {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Undo the equality transports surrounding the actual installed subdivision
and read at the corresponding original input site. -/
noncomputable def installedPowerInput (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site)
    (x : PowerInput (view 0 (run.flat i)).pack.layout) : PowerInput (input i).layout :=
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  orig.powerInput ((out.powerInput x).beforeSubdivision (data.routes.routes S.radius) (orig.site v))

theorem installed_power_read (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (w : PowerSlot Team Param exp) (x : PowerInput (view 0 (run.flat i)).pack.layout) :
    (installed run i t).powerRead w x = t.powerRead w (installedPowerInput run i (t.words.site w) x) := by
  let data := run.initialSites i
  let orig := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  let r := data.routes.routes S.radius
  exact (out.powerRead ((orig.tracked t).subdivide r) w x).trans
    (((orig.tracked t).subdivide_power_read r w (out.powerInput x)).trans (orig.powerRead t w _))

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterPowerRead
section
/-! # Pointwise original power bits on the complete enriched outer history

The pullback follows the actual retained site in every selected histogram and
subdivision. Starting with arbitrary final endpoint words, the result specifies
the original leaf, private assignment, parameter and exponent bit read there.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Adaptive Packing Cover Epoch Epoch.Round PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity Diagonal.ExternalSew
open private move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The nested team digits selecting the child cable words at an outer level. -/
noncomputable local instance outerReadPowerTeams {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

section Step
variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (M : EnrichedOuter.Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)
    (tags : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

/-- Pull the words supplied to a final epoch owner back to its chosen child site. -/
noncomputable def emitPowerInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) : PowerInput (c w.1.1).val.pack.layout := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  let old := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x
  exact EnrichedSiteReplay.installedPowerInput run w.1.1 ((tags w.1.1).words.site (w.1.2,w.2)) old

theorem emit_power_read (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    (emit M y hy pos c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (emitPowerInput y hy pos M c tags q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let run := M.run c
  let ts := fun i => EnrichedSiteReplay.installed run i (tags i)
  exact (DenseReplay.flat_power_read M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat ts q w x).trans
    (EnrichedSiteReplay.installed_power_read run w.1.1 (tags w.1.1) (w.1.2,w.2) _)

end Step

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : EnrichedOuter.Machine.{0,u} deep good V width)

/-- The same owner-word pullback on the branch index of the actual outer program. -/
noncomputable def advancePowerInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) :
    (q : (M.epoch n c).Index) → PowerInput ((M.epoch n c).term q).val.pack.layout → PowerInput (c w.1.1).val.pack.layout :=
  move (V := fun a => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout)
    (dite_eq_left hn : M.epoch n c = _).symm (fun j => emitPowerInput y hy pos (M n hn) c tags j w)

theorem advance_power_read (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tags : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (w : PowerSlot (Port (fan S) Team (n+1)) Param exp) (q : (M.epoch n c).Index)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    (advance M y hy pos n c tags q).powerRead w x =
      (tags w.1.1).powerRead (w.1.2,w.2) (advancePowerInput y hy pos M n hn c tags w q x) := by
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (hf : ∀ j x', (f j).powerRead w x' = (tags w.1.1).powerRead (w.1.2,w.2) (g j x')) :
      ∀ j x', (move (V := state) he.symm f j).powerRead w x' =
        (tags w.1.1).powerRead (w.1.2,w.2) (move (V := env) he.symm g j x') := by
    subst z'
    exact hf
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tags) (fun j => emitPowerInput y hy pos (M n hn) c tags j w)
    (fun j => emit_power_read y hy pos (M n hn) c tags j w) q x

variable {Hidden : Type} (bottom : Admissible good 0) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

private abbrev layout (n : ℕ) (c : Admissible good n) := c.val.pack.layout

/-- Reassemble the original input words for the chosen site through all the actual
outer histograms, taking exactly its child at every branch. -/
noncomputable def historyPowerInput : (n : ℕ) → n ≤ T → (z : Fin ((fan S)^n) → Hidden) →
    (q : (packHistory bottom M.epoch n).Index) → PowerSlot (Port (fan S) Team n) Param exp →
      PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout → PowerInput bottom.val.pack.layout
  | 0, _, _, _, _, x => x
  | n+1, hn, z, q, w, x =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q.1 j)
    historyPowerInput n h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) (advancePowerInput y hy pos M n h c tag w q.2 x)

/-- The terminal tracked read is the true original bit at the designated leaf and
inside batch, on the explicitly reassembled physical words for that retained site. -/
theorem terminal_power_read (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp) (x : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout) :
    let idx := portEquiv (fan S) Team T w.1
    (terminal M y hy pos bottom base q z).powerRead w x =
      (base (z idx.1)).powerRead (idx.2,w.2) (historyPowerInput y hy pos M bottom base T le_rfl z q w x) := by
  have nested (n : ℕ) (hn : n≤T) (q' : (packHistory bottom M.epoch n).Index) (z' : Fin ((fan S)^n) → Hidden)
      (w' : PowerSlot (Port (fan S) Team n) Param exp) (x' : PowerInput ((packHistory bottom M.epoch n).term q').val.pack.layout) :
      let idx := portEquiv (fan S) Team n w'.1
      (Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n z' q').powerRead w' x' =
        (base (z' idx.1)).powerRead (idx.2,w'.2) (historyPowerInput y hy pos M bottom base n hn z' q' w' x') := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let h := Nat.lt_of_succ_le hn
      let H := packHistory bottom M.epoch n
      let c := fun j : Fin (fan S) => H.term (q'.1 j)
      let sub := fun j : Fin (fan S) => fun i => z' (copyIndex (fan S) n (j,i))
      let tag := fun j => Outer.term (layout (good := good)) bottom M.epoch base (advance M y hy pos) n (sub j) (q'.1 j)
      exact (advance_power_read y hy pos M n h c tag w' q'.2 x').trans
        (ih h.le (q'.1 w'.1.1) (sub w'.1.1) (w'.1.2,w'.2) _)
  exact nested T le_rfl q z w x

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomBundlePowerRead
section
/-! # The individual power flag in a surviving bottom bundle

Each retained tile can have its own reconstructed endpoint words. The selected
copy reads its own cable slice and its numbered grouped exterior lane. A
passing product has all its constituent copies present.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing
open scoped Classical

variable {D exp copies : ℕ} {Team Param Gadget P A H : Type}
  [Fintype Team] [Fintype Param]
  {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)

/-- The actual local copy slice, including the grouped port bit at its concrete address. -/
def PowerInput.groupedCopy (i : Fin copies) (x : PowerInput (N.groupedRepeat width owner copies)) : PowerInput N :=
  ⟨fun e => Profile.blocks (x.edges e) i,fun p _ => let a := Network.repeatLane width lane copies (i,p); x.ports a.1 a.2⟩

variable (aligned : ∀ p, owner (lane p).1 = N.attach p) (t : H → Tracked Team Param Gadget exp N)
  (z : Fin copies → H) (w : PowerSlot (Fin copies × Team) Param exp)
  (x : PowerInput (N.groupedRepeat width owner copies))

/-- The grouped product uses the chosen copy's power word exactly when every copy
in this retained site passes. -/
theorem Tracked.groupedCopies_power_read (live : ∀ i, N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports ((t (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0) :
    (Tracked.groupedCopies width lane owner aligned t z).powerRead w x =
    (t (z w.1.1)).powerRead (w.1.2,w.2) (x.groupedCopy width lane owner w.1.1) := by
  let v := (t (z w.1.1)).words.site (w.1.2,w.2)
  let parts := fun i : Fin copies => N.read (t (z i)).tags (x.groupedCopy width lane owner i).edges
    (x.groupedCopy width lane owner i).ports v
  have pass : (∏ i, parts i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => live i
  change (if (∏ i, parts i) = 0 then false else _) = _
  rw [ite_eq_right pass]
  rfl

/-- Read the original hidden table through the equality identifying its routed
fine network with the fixed public bottom directory. -/
theorem Tracked.castLayout_power_read {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    (s.castLayout h).powerRead slot a = s.powerRead slot (Eq.mpr (congrArg PowerInput h) a) := by
  subst M
  rfl

/-- Arbitrary other copies read their tag at the chosen copy's site across
the same genuine layout equality. -/
theorem Tracked.castLayout_copy_tag {bits : P → ℕ} {L M : Network D P bits} (h : L = M)
    (s other : Tracked Team Param Gadget exp L) (slot : PowerSlot Team Param exp) (a : PowerInput M) :
    M.read (other.castLayout h).tags a.edges a.ports ((s.castLayout h).words.site slot) =
      L.read other.tags (Eq.mpr (congrArg PowerInput h) a).edges (Eq.mpr (congrArg PowerInput h) a).ports (s.words.site slot) := by
  subst M
  rfl

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

set_option maxHeartbeats 1600000

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g D q depth : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {copies : ℕ} (z : Fin copies → W.Hidden position)

private abbrev width (g : ℕ) := fun _ : Fin g => blockWidth (r*n) g
private noncomputable abbrev top :=
  (wiredGrid G q depth order position).groupedRepeat (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) order copies

/-- Slice one retained public tile and transport its true wires/ports back
onto the routed fine network of this witness. -/
noncomputable def seedCopyInput (a : PowerInput (top (G := G) position (copies := copies) (order := order))) (i : Fin copies) :
    PowerInput (W.seedGrid position) :=
  Eq.mpr (congrArg PowerInput (W.seedGrid_eq position)) (a.groupedCopy _ (wiredLane G _ Fintype.card_pos) order i)

/-- At a passing original tile, its actual grouped copy's power slot is exactly
the fine verifier's selected bit on the reconstructed cable and exterior lanes. -/
theorem bundle_power_read (w : PowerSlot (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n)
      (Nat.clog 2 (r*(2*d.val+1)+1))) (a : PowerInput (top (G := G) position (copies := copies) (order := order)))
    (live : ∀ i, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i))
      (W.seedCopyInput position a i).edges (W.seedCopyInput position a i).ports
      ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) ≠ 0) :
    (W.bundle (Gadget := Gadget) position copies z).powerRead w a =
      (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z w.1.1)).selected
        (W.seedCopyInput position a w.1.1).edges (W.seedCopyInput position a w.1.1).ports
        ((W.seedWords (Gadget := Gadget) position (z w.1.1)).site (w.1.2,w.2)) (w.1.2,w.2) := by
  let base (i : Fin copies) := (⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ :
    Tracked Unit _ Gadget _ (W.seedGrid position))
  let read (i : Fin copies) : PowerInput (wiredGrid G q depth order position) :=
    PowerInput.groupedCopy (N := wiredGrid G q depth order position) _ (wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos) order i a
  let original := W.seedGrid_eq position
  have alive (i : Fin copies) : (wiredGrid G q depth order position).read (W.seed (Gadget := Gadget) position (z i)).tags
      (read i).edges (read i).ports ((W.seed (Gadget := Gadget) position (z w.1.1)).words.site (w.1.2,w.2)) ≠ 0 := by
    intro fail
    exact live i ((Tracked.castLayout_copy_tag original (base w.1.1) (base i) (w.1.2,w.2) (read i)).symm.trans fail)
  let l := wiredLane G (Fintype.card (Fin q → Deck (depth+2))) Fintype.card_pos
  have h := Tracked.groupedCopies_power_read (N := wiredGrid G q depth order position)
    (width (r := r) (n := n) (Fintype.card (Fin q → Deck (depth+2)))) l order (wired_aligned G q depth order position)
    (W.seed (Gadget := Gadget) position) z w a alive
  exact h.trans (Tracked.castLayout_power_read original (base w.1.1) (w.1.2,w.2) (read w.1.1))


end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
