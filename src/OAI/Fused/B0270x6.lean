-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0256
import OAI.Fused.B0107x0
import OAI.Fused.B0259
import OAI.Fused.B0242

-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundHistory
section
/-!
# The actual physical output at a public histogram

The history stores its computed state, which can reindex a pack. The final
motion acts directly on the network produced by the last combining step.
Its tensor and its measured costs agree with the stored state, and its
midpoints satisfy the canonical convention by construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- The maximum over the individual input sites of a flat K^b leaf array. -/
noncomputable def maximumLeaf {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A)
    (cost : A → ℝ) := univ.sup' ⟨⟨0,pow_pos hk _⟩,mem_univ _⟩ (fun i => cost (flat i))

/-- Every physical input leaf is bounded by the maximum over this very tuple. -/
theorem leaf_le_maximum {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A) (cost : A → ℝ)
    (i : Fin (k^b)) : cost (flat i) ≤ maximumLeaf hk flat cost := le_sup' (fun j => cost (flat j)) (mem_univ i)

/-- A pointwise bound on the original leaf array holds at every nested leaf of the program. -/
theorem allLeaves_of_flat {k : ℕ} {A : Type*} (test : A → Prop) (b : ℕ) (flat : Fin (k^b) → A)
    (hf : ∀ i, test (flat i)) : allLeaves test b (leavesEquiv k A b flat) := by
  induction b with
  | zero => exact hf 0
  | succ n ih => exact fun i => ih (fun j => flat (copyIndex k n (i,j))) (fun j => hf _)

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Use the installed physical layout and local tables at the final physical node. -/
noncomputable def executed : (n : ℕ) → (F.system.layer n).Name →
    PlacedPack D (Port k P n) (width bits k n) K I (depth n)
  | 0, z => view 0 z
  | j+1, z => (F.step ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i))).result e z.2.2

set_option maxHeartbeats 2000000 in
/-- All measured state coordinates and the tensor survive any reindexing at storage. -/
theorem executed_coordinates (n : ℕ) (z : (F.system.layer n).Name) :
    (F.executed n z).pack.tensor = (view n ((F.system.layer n).state z)).pack.tensor ∧
    (F.executed n z).length = (view n ((F.system.layer n).state z)).length ∧
    (F.executed n z).concentration = (view n ((F.system.layer n).state z)).concentration := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j =>
    let i : Fin b := ⟨j,z.2.1.down⟩
    let c := fun a => (F.system.layer j).state (z.1 a)
    let x : (F.step i c).Index e := z.2.2
    exact ⟨funext (fun t => (F.tensor i c x t).symm),(F.length i c x).symm,(F.concentration i c x).symm⟩

/-- The actual output at every positive stage has the terminal midpoint convention. -/
theorem executed_canonical {n : ℕ} (hn : 0 < n) (z : (F.system.layer n).Name) : (F.executed n z).canonical := by
  cases n with
  | zero => omega
  | succ j => exact PlacedStep.result_canonical _ e _

/-- Attained terminal profiles for the original flat input tuple. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- Actual final placed network of an attained terminal profile. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (x : F.Hist flat) :=
  F.executed b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)

/-- Exact tensor expansion at the true final physical pack, with the original flat port ordering. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (ports : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor ports =
      ∑ x : F.Hist flat, (flattenPack b (F.terminal flat x).pack).tensor ports := by
  apply (F.system.tensor_flatHistories _ F.exact b le_rfl flat ports).trans
  apply sum_congr rfl
  intro x _
  rw [tensor_flattenPack,tensor_flattenPack]
  exact congrFun (F.executed_coordinates b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)).1.symm (nestedPorts bits k b ports)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundClosure
section
/-!
# Closing the one-epoch site estimate on actual physical histories

A fixed site budget and length-to-site coefficient are chosen before the
round count. A finite terminal template set, and the preparation constants
of those rounds, determine the common final motion list, site weight and
fan-in threshold. The resulting site potential is bounded on each attained
profile by half the largest of the original flat leaf potentials, plus the
tile-count term in (6.1). The exact tensor identity is on these same physical
layouts, with the original flat port ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

/-- Finiteness of the actual recursively nested port list. -/
@[instance_reducible] noncomputable def portFintype {k b : ℕ} {P : Type} [Fintype P] : Fintype (Port k P b) :=
  Fintype.ofEquiv (Fin (k^b) × P) (portEquiv k P b).symm

attribute [local instance] portFintype

/-- A physical starting state generated by exact subdivision of an input site pack. -/
structure InitialSites {I : Type} [Fintype I] {D d : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
    (p : PlacedPack D P bits R I d) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) where
  /-- Original input algebraic pack. -/
  pack : Pack D P bits R
  /-- Site names and allowed moves of every active cable. -/
  routes : SiteRoutes pack I d L
  /-- The stored initial state is exactly its tensor-preserving subdivision. -/
  realizes : p = routes.initialPlacedPack hδ

/-- The flat tensor of all actual routed inputs agrees with the flat tensor of
their initial geodesic equality subdivisions. -/
theorem input_tensor {I : Type} [Fintype I] {D k b l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]
    {L δ : ℝ} {hδ : 0 < δ} (state : Fin (k^b) → PlacedPack D P bits K I l)
    (sites : ∀ a, InitialSites (state a) L hδ)
    (x : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (sites i).pack)).tensor x =
      (parallelPacks (fun i => (state i).pack)).tensor x := by
  calc
    _ = ∏ i, (sites i).pack.tensor (fun p => x (i,p)) := Network.parallel_value _ _ x
    _ = ∏ i, (state i).pack.tensor (fun p => x (i,p)) := by
      apply prod_congr rfl
      intro i _
      have hs := congrArg (fun z : PlacedPack D P bits K I l => z.pack.tensor) (sites i).realizes
      exact congrFun (((sites i).routes.tensor_subdivided δ).symm.trans hs.symm) _
    _ = _ := (Network.parallel_value _ _ x).symm

/-- The site conclusion of (6.1) on all concrete histograms. The remaining inputs are the
physical measurement witnesses of each prepared combining step and the finite terminal
segment catalog established on those very steps. -/
theorem actual_site_epoch {I : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (hm : 0 < m) :
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∃ ν > (0:ℝ), ∃ h > (0:ℝ), ∃ b : ℕ, 0 < b ∧
    ∀ {δ : ℝ} (hδ : 0 < δ) (templates : Set (SegmentType I)), templates.Finite →
    ∃ (a H : ℕ) (A Cout : ℝ),
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view)
      (V : ℝ), 0 ≤ V → (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ (d : ℕ), depth b+1 = d+2+2*a → ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ),
      (∀ i : F.Hist flat, FitsCatalog (F.terminal flat i) templates (1/4)) →
      ∃ output : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) (d+1) L A Cout H,
        (∀ i, (output i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun z => (sites z).routes.potential weight) / 2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  classical
  obtain ⟨C,hC,prepare⟩ := terminal_catalog_rounding
  obtain ⟨L,hL,hgen,final⟩ := prepare I (1/4) (by norm_num)
  obtain ⟨ν,hν,h,hh,scale⟩ := exists_physical_epoch (I := I) e hm
  obtain ⟨b,hb,epoch⟩ := scale L (Fintype.card I*C) hL.le (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hC)
  refine ⟨L,hL,hgen,ν,hν,h,hh,b,hb,?_⟩
  intro δ hδ templates hT
  obtain ⟨a,H,Cout,hout,finish⟩ := final templates hT
  refine ⟨a,H,Fintype.card I*C,Cout,?_⟩
  intro B _ u v hu hv
  obtain ⟨weight,hw,E,hE,event⟩ := epoch B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k ek
  obtain ⟨hk,bound⟩ := ek
  refine ⟨hk,?_⟩
  intro P _ bits states depth view F V hV htiles hrows d hd flat sites fits
  let M := maximumLeaf hk id (fun z => (sites z).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)
  have start (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL.le hw (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)).2
  let leaf := leavesEquiv k (states 0) b flat
  have est := bound depth view F M V hM hV htiles hrows leaf (allLeaves_of_flat _ b flat start)
  let output (i : F.Hist flat) : SiteOutput (F.terminal flat i) (d+1) L (Fintype.card I*C) Cout H := (finish hd (F.terminal flat i)
    (F.executed_canonical hb _) (fits i)).some
  refine ⟨output,?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  obtain ⟨_,hW,hX⟩ := F.executed_coordinates b ((F.system.histories b le_rfl leaf).term i)
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (output i).width_le (mul_le_mul_of_nonneg_left (output i).concentration_le hw.le)).trans_eq
    (by
      change Fintype.card I*C*(F.executed b _).length + weight*(Cout*(F.executed b _).concentration) = _
      rw [hW,hX]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFlatReplay
section
/-! # Flattening a replay on the physically installed terminal pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Replay

open Crossing Shortening Adaptive Packing PlacedStep
open scoped BigOperators Classical

universe u

variable {k steps exp D m : ℕ} [NeZero D] {I P Team Param Gadget E : Type}
    [Fintype I] [Fintype Team] [Fintype Param] [Field E]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}

/-- Finiteness of the physical leaf port set at every tree height. -/
local instance flatReplayBatchFinite {n : ℕ} : Fintype (Port k Team n) := batchFinite k Team n

/-- Reorder each flat leaf's independently chosen private table into the
ordered physical tree of the geometry. -/
def flatInputs (leaf : A 0 → Network D P bits) :
    (n : ℕ) → (a : Fin (k^n) → A 0) → (∀ j, Tracked Team Param Gadget exp (leaf (a j))) →
      Inputs leaf Team Param Gadget exp n (leavesEquiv k (A 0) n a)
  | 0, _, t => t 0
  | n+1, a, t => fun i => flatInputs leaf n (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j)))

omit [NeZero D] in
/-- The flat leaf values are precisely the independent input product. -/
theorem flat_input_value (leaf : A 0 → Network D P bits) (values : Gadget → E)
    (n : ℕ) (a : Fin (k^n) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (leaf (a j)))
    (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    inputValue leaf values n (leavesEquiv k (A 0) n a) (flatInputs leaf n a t) (nestedPorts bits k n x) =
      ∏ i, ((t i).valued values).tensor (fun p => x (i,p)) := by
  induction n with
  | zero => exact (Fintype.prod_unique (fun i : Fin 1 => ((t i).valued values).tensor (fun p => x (i,p)))).symm
  | succ n ih =>
    let f := fun i : Fin (k^(n+1)) => ((t i).valued values).tensor (fun p => x (i,p))
    have he := (copyIndex k n).prod_comp f
    rw [Fintype.prod_prod_type] at he
    refine Eq.trans ?_ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => a (copyIndex k n (i,j)))
      (fun j => t (copyIndex k n (i,j))) (fun p => x (copyIndex k n (i,p.1),p.2))

variable (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) (pos : e.Entry → Gadget)

/-- Replay the last step before its storage renumbering. This is the pack on
which the terminal geometric width and incidence estimates are stated. -/
noncomputable def executedTag :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
      Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a →
      (q : (F.system.histories n hn a).Index) →
      Tracked (Port k Team n) Param Gadget exp (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, t, _ => t
  | n+1, hn, a, t, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Tracked.output e pos (F.step i c)
      (fun j => replay F save pos n hj.le (a j) (t j) (q.1 j)) q.2

/-- All earlier stages may use the physical storage adapter, and the last
stage can be read on its true unrenumbered terminal layout. -/
theorem executed_tensor (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (t : Inputs (fun a => (view 0 a).pack.layout) Team Param Gadget exp n a)
    (q : (F.system.histories n hn a).Index) (values : Gadget → E) (x : Ports (width bits k n)) :
    ((replay F save pos n hn a t q).valued values).tensor x =
      ((executedTag F save pos n hn a t q).valued values).tensor x := by
  cases n with
  | zero => rfl
  | succ n =>
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => state F n hj.le (a j) (q.1 j)
    exact Storage.tracked_tensor (save i c q.2) _ values x

/-- The tagged terminal summand on the true final site pack, with row-major
batch labels and the identical public wires as the geometric bound. -/
noncomputable def terminal (a : Fin (k^steps) → A 0)
    (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout) (q : F.Hist a) :
    Tracked (Fin (k^steps) × Team) Param Gadget exp (flattenPack steps (F.terminal a q).pack).layout := by
  let s := executedTag F save pos steps le_rfl (leavesEquiv k (A 0) steps a)
    (flatInputs _ steps a t) q
  exact ⟨s.flat.tags,s.flat.words.relabel (portEquiv k Team steps).symm⟩

/-- The full one-epoch parameter-ring expansion, with its real histogram
indices, true terminal layouts and all original batch labels. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = e.entry i)
    (a : Fin (k^steps) → A 0) (t : ∀ j, Tracked Team Param Gadget exp (view 0 (a j)).pack.layout)
    (x : Ports (fun q : Fin (k^steps) × P => bits q.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : F.Hist a, ((terminal F save pos a t q).valued values).tensor x := by
  let leaf := fun a => (view 0 a).pack.layout
  let tree := leavesEquiv k (A 0) steps a
  let t' := flatInputs leaf steps a t
  refine (flat_input_value leaf values steps a t x).symm.trans ?_
  refine (sum_replay F save pos values lookup steps le_rfl tree t' (nestedPorts bits k steps x)).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact executed_tensor F save pos steps le_rfl tree t' q values (nestedPorts bits k steps x)

end Diagonal.CellEntries.Replay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewAncestry
section
/-! # Tracing the actual owner of an exterior port through the shortening history

At a parallel node the child number prefixes the saved host. Subdivision
and profile sewing keep each old host at the left summand of the site
type. Storage may then renumber it. These maps identify the host of every
original processor input on the unrenumbered terminal pack as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Packing Adaptive CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- The concrete map on original vertices together with the attachment
of every original external port in the retained network. -/
structure Retains (N M : Network D P bits) where
  /-- Address of an original vertex after the layout operation. -/
  site : N.Site ↪ M.Site
  attach : ∀ p, M.attach p = site (N.attach p)

namespace Retains

variable {N M L : Network D P bits}

/-- The original vertex and port addresses. -/
def id (N : Network D P bits) : Retains N N := ⟨.refl _, fun _ => rfl⟩

/-- Compose two stages of the address history. -/
def trans (s : Retains N M) (t : Retains M L) : Retains N L :=
  ⟨s.site.trans t.site,fun p => (t.attach p).trans (congrArg t.site (s.attach p))⟩

/-- The saved live-row layout carries its actual vertex renumbering. -/
def store (s : Storage N M) : Retains N M := ⟨s.site.toEmbedding,s.attach⟩

/-- Initial or inter-epoch geodesic subdivision keeps all old attachments. -/
def subdivide (N : Network D P bits) (routes : N.WireRoutes) : Retains N (N.subdivide routes) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩,fun _ => rfl⟩

/-- Parallel composition retains each child's address under its own copy number. -/
def parallel {k : ℕ} {N M : Fin k → Network D P bits} (r : ∀ i, Retains (N i) (M i)) :
    Retains (Network.parallel N) (Network.parallel M) :=
  ⟨(Function.Embedding.refl (Fin k)).sigmaMap (fun i => (r i).site),
    fun p => congrArg (Sigma.mk p.1) ((r p.1).attach p.2)⟩

variable {k m d d' : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B] {E : Type*} [Field E]
    (e : PaidIdentity E D m) {child : Fin k → PlacedPack D P bits E I d}

/-- All old external bits attach to the retained vertex in the actual
simultaneous split and profile sewing of the measured step. -/
noncomputable def step (s : PlacedStep m B d' child) (q : s.Index e) :
    Retains (parallelPacks (fun i => (child i).pack)).layout (s.result e q).pack.layout :=
  ⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩

end Retains

universe u

variable {k m steps : ℕ} [NeZero D] {I E : Type} [Fintype I] [Field E]
    {A : ℕ → Type u} {B : Fin steps → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity E D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F)

/-- Vertex ancestry on the actual stored state at every attained public history. -/
noncomputable def savedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (Replay.state F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry n hj.le (a j) (q.1 j)).trans
      ((Retains.step e (F.step i c) q.2).trans (Retains.store (save i c q.2)))

/-- The last step is read before its storage renumbering. Earlier steps
follow the attained saved rows. -/
noncomputable def executedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout
      (F.executed n ((F.system.histories n hn a).term q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => Replay.state F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => savedAncestry F save n hj.le (a j) (q.1 j)).trans
      (Retains.step e (F.step i c) q.2)

/-- Flattening changes the public names of the ports in both networks;
the retained hosts have the same addresses. -/
def Retains.flat {R : Type*} {n : ℕ} {source target : Pack D (Port k P n) (width bits k n) R}
    (r : Retains source.layout target.layout) :
    Retains (flattenPack n source).layout (flattenPack n target).layout :=
  ⟨r.site,fun z => r.attach ((portEquiv k P n).symm z)⟩

/-- Terminal ancestry in the flat order of the original input array,
on the same physical output used by the geometric estimates. -/
noncomputable def terminalAncestry (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (flattenPack steps (parallelLeaves (fun x => (view 0 x).pack) steps
      (leavesEquiv k (A 0) steps a))).layout (flattenPack steps (F.terminal a q).pack).layout :=
  (executedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

section FlatNames

variable {k : ℕ} {X R : Type*} (leaf : X → Pack D P bits R)

/-- The nested disjoint union of the initial sites has the same row-major
leaf numbers as the flat physical array. -/
def originalNames : (n : ℕ) → (flat : Fin (k^n) → X) →
    (parallelLeaves leaf n (leavesEquiv k X n flat)).layout.Site ≃
      (parallelPacks fun i => leaf (flat i)).layout.Site
  | 0, flat => (Equiv.uniqueSigma fun i : Fin 1 => (leaf (flat i)).layout.Site).symm
  | n+1, flat =>
    (Equiv.sigmaCongrRight fun i : Fin k => originalNames n (fun j => flat (copyIndex k n (i,j)))).trans
      (Equiv.sigmaAssocProd.symm.trans (Equiv.sigmaCongrLeft (β := fun i => (leaf (flat i)).layout.Site) (copyIndex k n)))

omit [NeZero D] in
/-- The nested parallel attachment maps to the original host of that flat
leaf, including when many different slots occupy the same vertex. -/
theorem originalNames_attach (n : ℕ) (flat : Fin (k^n) → X) (p : Port k P n) :
    originalNames leaf n flat ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach p) =
      (parallelPacks fun i => leaf (flat i)).layout.attach (portEquiv k P n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let a := fun j => flat (copyIndex k n (i,j))
    exact congrArg (fun z : (j : Fin (k^n)) × (leaf (a j)).layout.Site =>
      (⟨copyIndex k n (i,z.1),z.2⟩ : (parallelPacks fun l => leaf (flat l)).layout.Site))
      (ih a p)

/-- The site map from the original flat input packs to the identically
ordered public ports of the flattened tree. -/
def flatOriginal (n : ℕ) (flat : Fin (k^n) → X) :
    Retains (parallelPacks fun i => leaf (flat i)).layout
      (flattenPack n (parallelLeaves leaf n (leavesEquiv k X n flat))).layout where
  site := (originalNames leaf n flat).symm.toEmbedding
  attach z := by
    let eqv := originalNames leaf n flat
    apply eqv.injective
    change eqv ((parallelLeaves leaf n (leavesEquiv k X n flat)).layout.attach ((portEquiv k P n).symm z)) =
      eqv (eqv.symm ((parallelPacks fun i => leaf (flat i)).layout.attach z))
    rw [eqv.apply_symm_apply]
    exact (originalNames_attach leaf n flat _).trans (congrArg _ ((portEquiv k P n).apply_symm_apply z))

end FlatNames

/-- The final physical site map from the genuinely flat array of original
leaf packs to the measured terminal output of this exact history. -/
noncomputable def terminalHosts (a : Fin (k^steps) → A 0) (q : F.Hist a) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (F.terminal a q).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans (terminalAncestry F save a q)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
