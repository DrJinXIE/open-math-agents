-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0065
import OAI.Fused.W0026b
import OAI.Fused.W0041
import OAI.Fused.W0020
import OAI.Fused.W0051
import OAI.Fused.W0071
import OAI.Fused.W0066
import OAI.Fused.W0033
import OAI.Fused.W0030
import OAI.Fused.W0024
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Fused.W0073
import OAI.Fused.W0053
import OAI.Fused.W0074

-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedTagRead
section
/-! # Pointwise read of the actual tagged seed program at its original inputs

Every original copy may prescribe its own hidden fine assignment. Its grouped
tile then has a unique compatible successful work bank exactly when the tagged
tile term survives. Its observations record no replacement-gadget occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2200000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance tagReadDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

variable {copies : ℕ} {Gadget : Type} (number : Gadget ↪ ℕ)

local notation3 "sl" => W.seedSlab position code siteID edgeID portID c
local notation3 "birth" => W.seedBorn position code siteID edgeID portID channels groups c copies

/-- The original guessed digits at this host lie at the start of each
one-copy work slab, whose physical extent is paid separately for every copy. -/
theorem seedBorn_work : (birth).work = copies*(sl).stride := rfl

/-- Fix precisely the independent internal fine wires of each original copy;
supplied lanes, staged use bits and the zero tail are checked by the actual program. -/
noncomputable def seedBirthPredicate (z : Fin copies → W.Hidden position) (work : ℕ → Bool) : Prop :=
  ∀ (i : Fin copies) (k : Fin (sl).guessed), work (i.val*(sl).stride+k.val) =
    ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k

/-- The complete tagged fiber of the routed grouped seed at arbitrary original
cable and port words and every tuple of original hidden assignments. -/
noncomputable def seedTagRead (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide pack₀ copies) c → Fin (copies*h₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide pack₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    Site.TagRead birth (inputWords (BottomRepeat.wide pack₀ copies) channels groups c a x)
      (fun work => W.seedBirthPredicate position code siteID edgeID portID c z (Site.Programs.extendWork work))
      ((W.bundle (Gadget := Gadget) position copies z).tags c a x) number := by
  apply weightedTagRead net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID channels groups
    c (fun v => rule₀ v.val) copies (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)
  · rw [W.bundle_alive_compact position c z a x]
    have hc (i : Fin copies) := W.seed_alive_compact (Gadget := Gadget) position (sidecarReport code) edgeID portID
      channels groups c copies (z i) i a x
    exact ⟨fun h => ⟨fun i => ((hc i).mp (h i)).1,fun i => ((hc i).mp (h i)).2⟩,
      fun h i => (hc i).mpr ⟨h.1 i,h.2 i⟩⟩
  · exact W.bundle_no_gadgets position z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterInstalledModels
section
/-! # Field factors on each actual routed subdivision

Both ends of an original cable are staged in the true physical incidence
order. New intermediate sites impose their equality guard. The prior field
models are transported through the original pack and saved placement equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- Equal capacities and occupied ordinals preserve every field model in the new naming. -/
theorem FieldModels.renumber {nf nq : ℕ} (model : FieldModels p edge port s values)
    (next : p.layout.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf = ne) (pcap : nq = np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    FieldModels p next ports s values := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- Reconcile the finite enumeration of nested ports with the enumeration at the outer boundary. -/
theorem FieldModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {K : Type} [Field K]
    (f g : Fintype P) (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (programs : @Site.Programs D P f bits p.layout) (values : ℕ → K)
    (model : @FieldModels D ne np K _ P f bits p edge port programs values) :
    @FieldModels D ne np K _ P g bits p edge port
      (BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.changePrivateInstance p.layout programs) values := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

/-- The genuine subdivision field model follows from the current programs' locality,
even if their initial private fibers have many successful guesses. -/
theorem FieldModels.subdivide {nf : ℕ} (route : p.layout.WireRoutes) (next : (p.layout.subdivide route).Edge ↪ Fin nf)
    (model : FieldModels p edge port s values) :
    let out : Pack D P bits K := ⟨p.layout.subdivide route,p.layout.subdivideTables route p.table⟩
    FieldModels out next port (Subdivision.subdividePrivatePrograms p.layout route edge next port s) values := by
  intro out v
  rcases v with v | j
  · exact ⟨(s v).program.local_retain (model v).1 _ _ ((Subdivision.covers p.layout route v edge next port).castOld (s v).size),
      Subdivision.original_models p.layout route v edge next port p.table (s v).program (s v).size (model v).1
        (fieldWeight values) (model v).2⟩
  · exact ⟨Subdivision.relay_local p.layout route next port j,Subdivision.relay_models p.layout route next port j
      (fieldWeight values) (by simp [fieldWeight]) p.table⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem model_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type} [Field K]
    {sh : Shape} {np : ℕ} {p q : Pack D P bits K} (h : p = q) (old : Rows sh p.layout) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K) (model : Site.Programs.FieldModels p old.edge port s values) :
    Site.Programs.FieldModels q (RowTrace.sameRows (congrArg Pack.layout h) old).edge port
      (samePrivatePrograms (congrArg Pack.layout h) s) values := by
  subst q
  exact model

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap) (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (values : ℕ → K) (childModels : ∀ j, Site.Programs.FieldModels (c j).val.pack (c j).val.rows.edge oldPort (old j) values)

include childModels in
/-- The actual installed inner leaf programs realize the field-valued routed subdivision. -/
theorem installedPrivatePrograms_models (i : Fin (fan S)) :
    Site.Programs.FieldModels (E.view 0 ((E.run c).flat i)).pack (fieldRows.layout.edges 0 ((E.run c).flat i))
      (rows.ports 0) (E.installedPrivatePrograms rows c old i) values := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ prior)
  have base := Site.Programs.FieldModels.renumber (c i).val.pack (c i).val.rows.edge oldPort (old i) values
    (childModels i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := model_same (run.originalPack i).symm (c i).val.rows port₀ (old i) values base
  have changed := Site.Programs.FieldModels.changePrivate f₀ f₁ a.pack raw.edge port₀ prior values ho
  have hs := Site.Programs.FieldModels.subdivide a.pack raw.edge (rows.ports 0) (changePrivateInstance _ prior) values
    (a.routes.routes S.radius) new.edge changed
  have saved := model_same (congrArg PlacedPack.pack a.realizes.symm) new (rows.ports 0) sub values hs
  exact Site.Programs.FieldModels.renumber (E.view 0 (run.flat i)).pack (E.installedFieldRows c i).edge
    (rows.ports 0) (E.installedPrivatePrograms rows c old i) values saved _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedInstalledTags
section
/-! # Birth observations on the actual enriched epoch's installed child directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries
open PackedHistoryCircuit.Normalized.EnrichedOuter

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
  (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
  (s : Site.Programs N) (tags : N.Tables (Entry Param Gadget))
  (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)

/-- Only the occupied numeric addresses determine the private observation fiber. -/
theorem TagModels.renumber {nf nq : ℕ} (model : TagModels N edge port s tags num pred)
    (next : N.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf=ne) (pcap : nq=np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    TagModels N next ports s tags num pred := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- The finite enumeration at the parent and the inner zero-level enumeration
give the same ordered input and private predicate on all birth words. -/
theorem TagModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {Param Gadget : Type*}
    (f g : Fintype P) (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (tags : N.Tables (Entry Param Gadget))
    (num : Gadget ↪ ℕ) (pred : N.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np P f bits Param Gadget N edge port progs tags num pred) :
    @TagModels D ne np P g bits Param Gadget N edge port (changePrivateInstance N progs) tags num pred := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open private sameStorage from OAI.Fused.B0300x5
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem tags_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {exp : ℕ} {sh : Shape} {np : ℕ} {N Q : Network D P bits}
    (h : N = Q) (rows : Rows sh N) (port : P ↪ Fin np) (s : Site.Programs N)
    (t : Tracked Team Param Gadget exp N) (num : Gadget ↪ ℕ) (p : N.Site → (ℕ → Bool) → Prop)
    (model : TagModels N rows.edge port s t.tags num p) :
    TagModels Q (RowTrace.sameRows h rows).edge port (samePrivatePrograms h s) ((sameStorage h).tracked t).tags
      num (carryPred (Retains.ofEq h).site p) := by
  subst Q
  have eqn : carryPred (Retains.ofEq (rfl : N=N)).site p = p := by
    funext v b
    exact propext (carryPred_old (Retains.ofEq (rfl : N=N)).site p v b)
  rw [eqn]
  intro v z x
  exact model v _ _

universe u
variable {D m start T exp : ℕ} [NeZero D] {K P Team Param Gadget : Type} [Field K] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (num : Gadget ↪ ℕ) (tag : ∀ j, Tracked Team Param Gadget exp (c j).val.pack.layout)
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (tag j).tags num (pred j))

include prior in
/-- Each installed inner leaf has the same conditioned original private fiber at
its retained host, on the exact edge rows and sorted port pins of the attained run. -/
theorem installedPrivatePrograms_tagModels (i : Fin (fan S)) :
    let run := E.run c
    TagModels (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0)
      (E.installedPrivatePrograms rows c old i) (EnrichedSiteReplay.installed run i (tag i)).tags num
      (carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i)) := by
  intro run
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let progs := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k:=fan S) (P:=P) (b:=t)
  let f₁ := portFintype (k:=S.fanIn) (P:=Port (fan S) P t) (b:=0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let moved := (sameStorage orig).tracked (tag i)
  let pr := carryPred (Retains.ofEq orig).site (pred i)
  let r := a.routes.routes S.radius
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs)
  have base := TagModels.renumber (c i).val.pack.layout (c i).val.rows.edge oldPort (old i) (tag i).tags num (pred i)
    (prior i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := tags_same orig (c i).val.rows port₀ (old i) (tag i) num (pred i) base
  have changed := TagModels.changePrivate f₀ f₁ a.pack.layout raw.edge port₀ progs moved.tags num pr ho
  have hs := Subdivision.subdivide_tagModels a.pack.layout r raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ progs) moved.tags num pr changed
  have hsave := tags_same saved new (rows.ports 0) sub (moved.subdivide r) num
    (carryPred (Retains.subdivide a.pack.layout r).site pr) hs
  have names : carryPred (Retains.ofEq saved).site (carryPred (Retains.subdivide a.pack.layout r).site pr) =
      carryPred (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site (pred i) := by
    let f := (Retains.ofEq orig).site
    let g := (Retains.subdivide a.pack.layout r).site
    let h := (Retains.ofEq saved).site
    exact (carryPred_trans g h (carryPred f (pred i))).trans (carryPred_trans f (g.trans h) (pred i))
  rw [names] at hsave
  exact TagModels.renumber _ (E.installedFieldRows c i).edge (rows.ports 0) (E.installedPrivatePrograms rows c old i)
    (EnrichedSiteReplay.installed run i (tag i)).tags num _ hsave _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkOuter
section
/-! # Physical readback along the complete selected outer history

Each local guess is the canonical inner histogram word of the actual epoch.
The outer circuit applies its step to the previously evaluated child banks.
Its terminal private programs are the recursively installed programs on this
very pack-history term, with all subdivisions and dense saves included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
variable {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
variable {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
variable {deep : S.floor+1+S.drop*T ≤ start} (M : Machine.{0,u} deep good V w)

variable (bottom : Admissible good 0)

variable {Z : ℕ → Type} [∀ t, Fintype (Z t)] (steps : Steps (fan S) T Z (Guess S start w))
variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
variable (read : ∀ n (a : Admissible good n), Site.Programs a.val.pack.layout → (Z n → Bool) → Prop)

/-- On the canonical history bits, the actual compiled outer tree satisfies
the same readback property of the real private programs proved by its
subdivision, inner tree and terminal placement at each active epoch. -/
theorem private_pack_output {σ : Type} [Fintype σ] (f : Frame σ (Z 0)) (x : σ → Bool)
    (base : Site.Programs bottom.val.pack.layout) (leaf : read 0 bottom base (f.eval x))
    (next : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ i, Site.Programs (c i).val.pack.layout) (y : Fin (fan S) → Z n → Bool),
      (∀ i, read n (c i) (old i) (y i)) → ∀ q : (M.epoch n c).Index,
      read (n+1) ((M.epoch n c).term q) (M.stepPrivatePrograms rows number hn c old q)
        (fun z => (steps n hn).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits hn c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    read n ((packHistory bottom M.epoch n).term q) (M.historyPrivatePrograms rows number bottom base n hn q)
      (output steps n hn (repeatLeaf (fan S) f n) x (M.packBits bottom n hn q)) := by
  induction n with
  | zero =>
    have hz := output_zero steps f x (M.packBits bottom 0 hn q)
    exact hz.symm ▸ leaf
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let old (i : Fin (fan S)) := M.historyPrivatePrograms rows number bottom base n h.le (q.1 i)
    let y (i : Fin (fan S)) := output steps n h.le (repeatLeaf (fan S) f n) x (M.packBits bottom n h.le (q.1 i))
    have localRead (i : Fin (fan S)) : read n (c i) (old i) (y i) := ih h.le (q.1 i)
    have he : output steps (n+1) hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q) =
        fun z => (steps n h).eval (Sum.elim (fun j => y j.1 j.2) (M.epochBits h c q.2)) (.inl z) :=
      funext (output_succ steps n hn (repeatLeaf (fan S) f (n+1)) x (M.packBits bottom (n+1) hn q))
    rw [he]
    exact next n h c old y localRead q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterCompilerRows
section
/-! # Compiler rows of every attained outer history

The selected epoch first subdivides its real child networks, then executes
the chosen normalized histories and returns their flat private banks.
Throughout the outer recursion the public row count, one-copy table size,
relative field scale and global ID scale retain their initial uniform bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing

namespace Subdivision

open Shortening

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- Subdivision leaves inherited box tables in place, and its newly born
equality relays have empty box lists. -/
theorem subdividePrivatePrograms_splitFields {V U : ℕ} (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.SplitFields V U) (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).program.SplitFields V U := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Subdivision

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1800000

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Transporting the actual site family to an equal stored layout preserves
every pointwise property of its executable programs. -/
theorem samePrivatePrograms_forall (Q : Site → Prop) {N M : Network D P bits} (h : N = M) (old : Site.Programs N)
    (good : ∀ v, Q (old v).program) : ∀ v, Q (samePrivatePrograms h old v).program := by
  subst M
  exact good

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Every physically subdivided child enters its actual inner epoch with
the same fixed row bounds and local/global scalar scales. -/
theorem installedPrivatePrograms_compilerFields {L U : ℕ}
    (h : ∀ j v, (old j v).program.CompilerFields e L U) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.CompilerFields e L U := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let Q := fun s : Site => s.CompilerFields e L U
  have priorBound := samePrivatePrograms_forall Q orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have localBound (v) : Q (src v).program := priorBound v
  have subBound (z) : Q (sub z).program :=
    ⟨Subdivision.subdividePrivatePrograms_compilerRows (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) e src (fun v => (localBound v).1) z,
      Subdivision.subdividePrivatePrograms_splitFields (P := Port S.fanIn (Port (fan S) P t) 0)
        a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src (fun v => (localBound v).2) z⟩
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Q saved sub subBound

/-- Actual output at a selected outer histogram, after the independent child
subdivisions, the entire inner history and the final flat port transport. -/
theorem privatePrograms_compilerFields {L U : ℕ} (number : e.Entry → ℕ)
    (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U) (h : ∀ j v, (old j v).program.CompilerFields e L U)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.CompilerFields e L U := by
  let src := E.installedPrivatePrograms rows c old
  let flat := (E.run c).flat
  have ini := E.installedPrivatePrograms_compilerFields rows c old h
  have shapes := E.F.flatPrivatePrograms_compilerRows E.saveNames rows number flat src q (fun i v => (ini i v).1)
  have fields := E.F.flatPrivatePrograms_splitFields E.saveNames rows number flat src q hL ids (fun i v => (ini i v).2)
  exact fun v => ⟨shapes v,fields v⟩

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

omit [∀ t, Fintype (W t)] in
private theorem choice_forall {n : ℕ} (Q : Site → Prop) {Z Y : ProfileSum (Admissible good (n+1))}
    (h : Z = Y) (prog : ∀ q : Y.Index, Site.Programs (Y.term q).val.pack.layout)
    (ok : ∀ q v, Q (prog q v).program) :
    ∀ q v, Q ((Eq.mpr (congrArg (fun z => ∀ q : z.Index, Site.Programs (z.term q).val.pack.layout) h) prog) q v).program := by
  subst Z
  exact ok

/-- The public branch at a live outer depth is the selected epoch's
concrete histogram. Any pointwise property proved on that epoch's output
holds on the transported private program. -/
theorem stepPrivatePrograms_forall (Q : Site → Prop) {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q v, Q ((M n hn).privatePrograms (rows n hn) c old number q v).program) :
    ∀ (q : (M.epoch n c).Index) v, Q ((M.stepPrivatePrograms rows number hn c old q v).program) := by
  let E := M n hn
  have live : M.epoch n c = E.choice c := dite_eq_left hn
  exact choice_forall Q live (E.privatePrograms (rows n hn) c old number) step

/-- The selected live branch of one outer step preserves all compiler field
bounds on its actual returned site programs. -/
theorem stepPrivatePrograms_compilerFields {n L U : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (hL : tableLimit e ≤ L)
    (ids : ∀ z, number z ≤ U) (prior : ∀ j v, (old j v).program.CompilerFields e L U) :
    ∀ (q : (M.epoch n c).Index) v, (M.stepPrivatePrograms rows number hn c old q v).program.CompilerFields e L U := by
  exact M.stepPrivatePrograms_forall rows number (fun s => s.CompilerFields e L U) hn c old
    ((M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Induction through the actual outer epoch ordinals. Every independent
child supplies its own previous site program at its own selected history. -/
theorem historyPrivatePrograms_forall (Q : ℕ → Site → Prop)
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout), (∀ j v, Q n (old j v).program) →
      ∀ q v, Q (n+1) ((M n hn).privatePrograms (rows n hn) c old number q v).program)
    (initial : ∀ v, Q 0 (base v).program) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, Q n ((M.historyPrivatePrograms rows number bottom base n hn q v).program) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    exact M.stepPrivatePrograms_forall rows number (Q (n+1)) (Nat.lt_of_succ_le hn) _ _
      (step n (Nat.lt_of_succ_le hn) _ _ (fun j => ih (Nat.le_of_succ_le hn) (q.1 j))) q.2

/-- All sites in all actual attained outer histories receive the uniform
bounds of the input family. The width and table constants precede the depth,
the histogram choices, and the final site. -/
theorem historyPrivatePrograms_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.CompilerFields e L U := by
  exact M.historyPrivatePrograms_forall rows number bottom base (fun _ s => s.CompilerFields e L U)
    (fun n hn c old prior => (M n hn).privatePrograms_compilerFields (rows n hn) c old number hL ids prior)
    initial n hn q

/-- On the owner-sorted directory of any attained outer history, the
public profile checker, record serializer, and private box serializer all
receive the bounds proved for that very history. Final incidence bindings
and arbitrary physical placement offsets are included in the statement. -/
theorem historyDirectory_compilerFields {L U : ℕ} (hL : tableLimit e ≤ L) (ids : ∀ z, number z ≤ U)
    (initial : ∀ v, (base v).program.CompilerFields e L U) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory bottom M.epoch n).Index) :
    let N := ((packHistory bottom M.epoch n).term q).val.pack.layout
    let state := fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Port (fan S) P n ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.ProfileWidths ∧ (∀ r ∈ dir.records, (CellSparse.Packet.record r).length ≤ 16*(e.count+1)) ∧
        ∀ fs ∈ dir.boxes, ∀ f ∈ fs, f.TableBound (tableLimit e) ∧ f.FieldBound L ∧ f.IDBound U := by
  intro N state ns ne np siteID edgeID portID owner cell c reports dir
  have h := M.historyPrivatePrograms_compilerFields rows number bottom base hL ids initial n hn q
  have ht := sortedDirectory_tableBound N cell siteID edgeID portID owner state c reports (fun v => (h v).1.2.2)
  have hf := sortedDirectory_splitFields N cell siteID edgeID portID owner state c reports (fun v => (h v).2)
  exact ⟨FinalCell.directory_profileWidths owner N cell siteID edgeID portID state c reports
      (fun v _ => (h v).1.1),
    FinalCell.directory_rowBound owner N cell siteID edgeID portID state c reports (by omega)
      (fun v _ => (h v).1.2.1),fun fs hx f hy => ⟨ht fs hx f hy,hf fs hx f hy⟩⟩

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterSignFree
section
/-! # Positive weights of private assignments in the attained terminal cells

All actual original, subdivision, crossing and paid private factors have
positive observation signs. The source coefficients travel as reported
field entries. The terminal private assignment therefore contributes one
exactly when the box observations, wiring records and count words agree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 2500
set_option maxHeartbeats 1600000

universe u

variable {D m start T : ℕ} [NeZero D] {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1200000 in
/-- The actual physical subdivision and dense stored child layouts retain
positive observations at the start of each selected epoch. -/
theorem installedPrivatePrograms_signFree (h : ∀ j v, (old j v).program.SignFree) (i : Fin (fan S)) :
    ∀ v, (E.installedPrivatePrograms rows c old i v).program.SignFree := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  have hp := samePrivatePrograms_forall Site.SignFree orig (old i) (h i)
  let src : Site.Programs (P := Port S.fanIn (Port (fan S) P t) 0) a.pack.layout :=
    changePrivateInstance a.pack.layout prior
  let sub := Subdivision.subdividePrivatePrograms (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src
  have hs (v) : (src v).program.SignFree := hp v
  have hz := Subdivision.subdividePrivatePrograms_signFree (P := Port S.fanIn (Port (fan S) P t) 0)
    a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0) src hs
  exact samePrivatePrograms_forall (P := Port S.fanIn (Port (fan S) P t) 0) Site.SignFree saved sub hz

/-- Each genuine returned histogram carries positive private observation
signs, independently of the numerical values of the paid entries. -/
theorem privatePrograms_signFree (number : e.Entry → ℕ) (h : ∀ j v, (old j v).program.SignFree)
    (q : E.F.Hist (E.run c).flat) : ∀ v, (E.privatePrograms rows c old number q v).program.SignFree :=
  E.F.flatPrivatePrograms_signFree E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q
    (E.installedPrivatePrograms_signFree rows c old h)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every site on every selected outer history has positive private
observation signs. -/
theorem historyPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, (M.historyPrivatePrograms rows number bottom base n hn q v).program.SignFree :=
  M.historyPrivatePrograms_forall rows number bottom base (fun _ => Site.SignFree)
    (fun n hn c old prior => (M n hn).privatePrograms_signFree (rows n hn) c old number prior) h n hn q

variable (q : (packHistory bottom M.epoch T).Index)
/-- The physically flattened terminal host retains the positive signs of its
current program on the selected outer history. -/
theorem terminalPrivatePrograms_signFree (h : ∀ v, (base v).program.SignFree) :
    ∀ v, (M.terminalPrivatePrograms rows number bottom base q v).program.SignFree :=
  M.historyPrivatePrograms_signFree rows number bottom base h T le_rfl q

/-- The actual final owner-sorted cell directory has no private sign toggle,
including all original site tables and all selected paid tables. -/
theorem terminalDirectory_signFree (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)),
      (FinalCell.directory owner N cell siteID edgeID portID state c reports).SignFree := by
  intro N state ns ne np siteID edgeID portID owner cell c reports
  exact sortedDirectory_signFree N cell siteID edgeID portID owner state c reports
    (M.terminalPrivatePrograms_signFree rows number bottom base q h)

/-- For the actual complete bit assignment, the local signed contribution
is exactly the indicator of the passing observations, wiring and counts. -/
theorem terminalDirectory_weight_eq (h : ∀ v, (base v).program.SignFree) :
    let N := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let state := fun v => (M.terminalPrivatePrograms rows number bottom base q v).program
    ∀ {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
      (portID : Fin ((fan S)^T) × P ↪ Fin np) (owner : Fin ns → ℕ) (cell : N.Site → ℕ)
      (c : ℕ) (reports : List (List ℕ)) (bank : ℕ → Bool),
      let dir := FinalCell.directory owner N cell siteID edgeID portID state c reports
      dir.weight bank = if ∃ os, dir.observations bank = some os ∧
        (∀ r ∈ dir.records, r.Valid dir.boxes bank) ∧ CellSparse.countsValid bank reports os then 1 else 0 := by
  intro N state ns ne np siteID edgeID portID owner cell c reports bank dir
  exact (M.terminalDirectory_signFree rows number bottom base q h siteID edgeID portID owner cell c reports).weight_eq bank

end Machine

end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnBirthGuards
section
/-! # Guard invariants after replay and the final exterior incidence stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {F : Type} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity F D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)

omit [NeZero D] in
private theorem fresh_relative (p : Site) (h : FreshBoxes e number p) : p.RelativeBoxes := by
  intro fs mem f hf off
  rcases h with empty | ⟨a,v,eq⟩
  · simp [empty] at mem
  · rw [eq] at mem
    obtain rfl := List.mem_singleton.mp mem
    obtain rfl := List.mem_singleton.mp hf
    rfl

/-- Sparse boxes, guard locality, sign and row schema hold at each true
retained, paid and relay vertex after the exterior rows have been appended. -/
theorem terminal_sewn_guard {L U : ℕ} (hL : tableLimit e ≤ L) (hu : ∀ z, number z ≤ U)
    (h : ∀ v, (base v).birth.Local ∧ (base v).birth.RelativeBoxes ∧
      (base v).program.CompilerFields e L U ∧ (base v).program.SignFree)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site)
    (width : ℕ) (intervals : List SewnField.Interval) :
    let lineage := M.terminalPrivatePrograms rows number bottom base q v
    let p := SewnField.stage lineage.program width intervals
    lineage.birth.Local ∧ p.Schema ∧ p.RelativeBoxes ∧ p.SignFree := by
  intro lineage p
  have birth : lineage.birth.Local ∧ lineage.birth.RelativeBoxes := by
    rcases M.terminalPrivateBirthInfo rows number bottom base q v with ⟨⟨i,u⟩,rfl⟩ | fresh
    · dsimp only [lineage]
      rw [M.terminalPrivatePrograms_birth rows number bottom base q i u]
      exact ⟨(h u).1,(h u).2.1⟩
    · exact ⟨fresh.1,fresh_relative number _ fresh.2⟩
  have relative : lineage.program.RelativeBoxes := by
    unfold Site.RelativeBoxes
    rw [lineage.boxes_eq_birth]
    exact birth.2
  have fields := M.historyPrivatePrograms_compilerFields rows number bottom base hL hu
    (fun u => (h u).2.2.1) T le_rfl q v
  exact ⟨birth.1,SewnField.stage_schema _ _ _ fields.1.1,SewnField.stage_relativeBoxes _ _ _ relative,
    M.terminalPrivatePrograms_signFree rows number bottom base q (fun u => (h u).2.2.2) v⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end
