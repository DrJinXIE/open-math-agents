-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0109p0
import OAI.Fused.W0108
import OAI.Fused.W0089b
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Fused.W0109p1
import OAI.Fused.W0102
import OAI.Fused.W0007
import OAI.Fused.B0349x1
import OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
import OAI.Fused.W0100
import OAI.Computability.BorderVNP.PackedHistorySewnTagModels

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section
/-! # The work and extent computed at every true leaf of an outer compilation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "leafPins" => WithWidths (stagePins 0) (V 0) w
local notation3 "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

/-- The true batched subdivision, with the inherited work and its updated extent at each
scheduled site. The two static port arrays are shared by all children. -/
noncomputable def widthPre : Frame (Fin (fan S) × child) (Fin (fan S) × leafPins) :=
  Prep.batch (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

theorem widthPre_size : (A.widthPre hv p fit).size ≤ A.pre.size + 1 + fan S*Prep.charge (V 0) (E 0) n w :=
  Prep.batch_size (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

/-- Geometric pins from this common pass are the previously compiled subdivision pins. -/
theorem widthPre_geo (i : Fin (fan S)) (j : stagePins 0) :
    (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j) = A.pre.eval (fun z => y z.1 (.inl z.2)) (i,j) :=
  Prep.batch_geo (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre (Function.uncurry y) i j

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))
local notation3 (prettyPrint := false) "a" => (A.epoch.run c).flat

/-- Attached exterior arguments have the same integer site address after the actual
subdivision. Their constant widths and zero padding also carry into its named leaves. -/
theorem widthPre_ports
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (i : Fin (fan S)) :
    port.Reads (a i).val.placed.pack.layout (a i).val.names.sites (rows.ports 0) := by
  have loc (z : Port (fan S) P t) :
      ((a i).val.names.sites ((a i).val.placed.pack.layout.attach z)).val =
        ((c i).val.rows.site ((c i).val.pack.layout.attach z)).val := by
    let atRow (u : Inner S start t V E cap w P bits 0) := (u.val.names.sites (u.val.placed.pack.layout.attach z)).val
    exact (congrArg atRow (congrFun (A.returned c).leaves i)).trans ((A.input c).originalSiteRow i z)
  exact ⟨fun z => ((portOK i).attach z).trans (loc z).symm,(portOK i).size,(portOK i).hole⟩

/-- The complete geometric result on the real named child. -/
theorem widthPre_assigned (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words) (i : Fin (fan S)) :
    (fun j => (A.widthPre hv p fit).eval (Function.uncurry y) (i,.inl j)) = (a i).val.words := by
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  funext j
  rw [A.widthPre_geo hv p fit y i j,hc]
  exact congrFun (A.epoch.initial c i) j

/-- Physical readback of both augmented pre-frame columns on every child of the actual
compiled epoch. The same bound and same fixed gate program handle all admissible tuples. -/
theorem widthPre_covers (geo : ∀ i, y i ∘ Sum.inl = (c i).val.words)
    (previous : ∀ i, WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (portOK : ∀ i, port.Reads (c i).val.pack.layout (c i).val.rows.site (rows.ports 0))
    (width : ∀ j, port.width j < 2^w)
    (room : ∀ i v, (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w)
    (i : Fin (fan S)) (b : Bool) :
    WorkWords.Covers (a i).val.names.sites
      (fun v => let s := (A.epoch.installedPrivatePrograms rows c old i v).program; if b then s.size else s.work)
      (assignedColumn b) (fun j => (A.widthPre hv port fit).eval (Function.uncurry y) (i,j)) := by
  let g := A.pre.eval (fun z => y z.1 (.inl z.2))
  let x := Sum.elim (Function.uncurry y) g
  let readOld := Prep.prevPin (Old := outer t) (s := shape t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let ep := Prep.endPin (s := shape t) (Old := outer t) (V := V 0) (E := E 0) (w := w)
    (B := leafData) i
  let prev := Frame.initial (Sum.inl (β := Bool) ∘ readOld)
  let aug := (constants _).eval x
  have oldRead : WorkWords.Covers (c i).val.rows.site (fun v => (old i v).program.size) prev aug :=
    (previous i).of_bits (fun r j => by
      rw [show prev.eval aug (r,j) = aug (.inl (readOld (r,j))) from Frame.initial_eval ..]
      rw [show aug = Sum.elim x id from constants_eval x]
      exact (Frame.initial_eval (fun z : Fin (shape t).sites × Fin w => (Sum.inr (z.1,true,z.2) : child))
        (y i) (r,j)).symm)
  have sub := A.installedWork_covers rows c old i hv prev aug oldRead
  have hc : (fun z : Fin (fan S) × outer t => y z.1 (.inl z.2)) = childWords c := by
    funext z
    exact congrFun (geo z.1) z.2
  have saved : (fun j => g (i,j)) = (a i).val.words := by
    dsimp only [g]
    rw [hc]
    exact A.epoch.initial c i
  let placed := (a i).val.placed
  let dir := (a i).val.names
  have ready : Shortening.PublicEndpoints.Represents placed.pack.layout dir.sites dir.cables dir.dummy (x ∘ ep) := by
    have eq : x ∘ ep = ((a i).val.words ∘ Sum.inr) ∘ Sum.inr := by
      funext j
      exact congrFun saved (.inr (.inr j))
    rw [eq]
    exact (a i).property.reads.geometry.names
  have hp := A.widthPre_ports rows c port portOK i
  have out := Prep.cell_covers ⌈S.budget/S.radius⌉₊ hv readOld ep port fit placed.pack.layout dir.sites dir.cables dir.dummy
    (rows.ports 0) x (A.epoch.installedPrivatePrograms rows c old i) sub ready hp width (room i) b
  apply out.of_bits
  intro r j
  simp only [assignedColumn,Frame.initial_eval,column,Frame.select_eval]
  exact Prep.batch_width (s := shape t) (B := leafData) ⌈S.budget/S.radius⌉₊ hv port fit A.pre
    (Function.uncurry y) i b r j

/-- The actual per-tile bank budget before subdivision pays for the extent of every
new leaf, including the previous tape and all of its new incident wires. -/
theorem widthPre_room {B : ℕ}
    (within : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (bound : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) (v) :
    (A.epoch.installedPrivatePrograms rows c old i v).program.size < 2^w := by
  let leaf := A.epoch.view 0 ((A.epoch.run c).flat i)
  let pr := A.epoch.installedPrivatePrograms rows c old i
  let data := Subdivision.publicProgramData pr
  let tile := fun u => productAddress (S.level (offset S start t) 0) (leaf.site u)
  have cap := A.epoch.installedPrivatePrograms_bank_within rows c old true B within i (tile v)
  have loaded := InheritedBank.payload_incoming_le leaf.pack.layout data.prior data.payload v (fun u => tile u = tile v) rfl
  have size : (pr v).program.size ≤ data.payload v+incoming leaf.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  exact size.trans_lt ((loaded.trans ((Nat.le_add_left _ 1).trans cap)).trans_lt bound)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepRoom
section
/-! # Width of the actual subdivision banks at a compiled epoch input

A retained bank stores the old site's entire program followed by the new incoming words.
At a relay the new incoming words are also part of the installed bank. The tracked
child capacity therefore pays for all three numerical guards of the frozen prep writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.PhysicalEpochs Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem raw_room {D d j np w : ℕ} {P K : Type} [Field K] [fin : Fintype P]
    {bits : P → ℕ} (outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L)
    (hl : j = d) (hp : init.pack = p) (hr : HEq init.routes r)
    (row : Rows s p.layout) (old : @Site.Programs D P fin bits p.layout) (ports : P ↪ Fin np)
    (fit : let orig := congrArg Pack.layout hp.symm
      let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
      let raw := RowTrace.sameRows orig row
      let new := raw.siteRoutes init.routes δ
      let prior := @samePrivatePrograms D P fin bits _ _ orig old
      let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
        (init.routes.routes δ) raw.edge new.edge ports (changePrivateInstance (fin := fin) (fin' := outFin) _ prior)
      let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
      ∀ v, (actual v).program.size < 2^w) :
    (∀ v, @incoming D P fin bits p.layout v < 2^w) ∧ (∀ v, @incoming D P fin bits (r.subdivided δ).layout v < 2^w) ∧
      ∀ v, (old v).program.size + @incoming D P fin bits (r.subdivided δ).layout (.inl v) < 2^w := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  let new := row.siteRoutes r δ
  let sub := Subdivision.subdividePrivatePrograms p.layout (r.routes δ) row.edge new.edge ports old
  have bound (v) : (sub v).program.size < 2^w := fit v
  have retained (v) : (old v).program.size + incoming (r.subdivided δ).layout (.inl v) < 2^w :=
    bound (.inl v)
  refine ⟨?_,?_,retained⟩
  · intro v
    calc incoming p.layout v = (old v).program.incoming := (old v).size.symm
         _ ≤ (old v).program.size := Nat.le_add_left _ _
         _ < 2^w := (Nat.le_add_right _ _).trans_lt (retained v)
  · intro v
    calc incoming (r.subdivided δ).layout v = (sub v).program.incoming := (sub v).size.symm
         _ ≤ (sub v).program.size := Nat.le_add_left _ _
         _ < 2^w := bound v

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

set_option maxHeartbeats 1600000 in
/-- The real child tile capacity and the actual leaf word bound imply all three guards on
the raw route consumed by the selected prep writer, before it is renamed to its saved layout. -/
theorem prep_room (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) {B : ℕ}
    (childCap : ∀ i, SiteCap (c i).val.route (Subdivision.publicProgramData (old i)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (i : Fin (fan S)) :
    (∀ v, incoming (c i).val.pack.layout v < 2^w) ∧
      (∀ v, incoming ((routes deep ht c i).subdivided S.radius).layout v < 2^w) ∧
      ∀ v, (old i v).program.size+incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w := by
  let run := (A.returned c).run
  exact raw_room (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    (run.flat i).val.placed (run.initialSites i) (c i).val.pack (routes deep ht c i)
    (S.start_level (offset S start t)) (run.originalPack i) (run.originalRoutes i)
    (c i).val.rows (old i) (rows.ports 0) (A.widthPre_room rows c old childCap leafFit i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedPre
section
/-! # The actual width and frozen-record pre-frame of the selected outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing Inherited WorkWords FrozenTape EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "new" => before S start t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
local notation3 "old" => Boundary.Pins S start (boundaryShape S start) w t
local notation3 "A" => ProductSlots (Fintype.card (Cube D)) (depth S start t+1)
local notation3 (prettyPrint := false) "widths" => (C.atLevel t ht).widthPre
variable (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)

/-- The old route's raw endpoint pins, shared by all child tapes. -/
def priorEndpoints (j : Inputs A (shape₀).sites (shape₀).edges w w) : old := .inr (.inr j)

/-- Compute all subdivided endpoint fields, inherited and fresh records, and work widths on
the same complete tuple of actual outer children. -/
noncomputable def tapePre :
    Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0) :=
  PrepBatch.batch (s := shape₀) (extra := interiors S) (B := leafB) Fmt (priorEndpoints (S := S) (start := start) (w := w) t)
    ports fit ((widths) rfl ports fit)

/-- Explicit cost of the batch, charged to the original geometric subdivision once.
Each leaf contributes its width directory and its actual old-tape lookup and fresh record rows. -/
theorem tapePre_size : (tapePre C base t ht ports fit).size ≤ (C.atLevel t ht).pre.size +
    4 + fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w +
    ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
      (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i := by
  have batch := PrepBatch.batch_size (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit)
  have pre := (C.atLevel t ht).widthPre_size (hv := rfl) ports fit
  let charge := fan S * Prep.charge (new).sites (new).edges (portSlots S start t 0) w
  let leaves := ∑ i : Fin (fan S), PrepBatch.leafCharge (B := leafB) (s := shape₀) (extra := interiors S) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit i
  have prep : ((widths) rfl ports fit).size ≤ (C.atLevel t ht).pre.size+1+charge := pre
  have combined : (tapePre C base t ht ports fit).size ≤ ((widths) rfl ports fit).size+3+leaves := batch
  change _ ≤ (C.atLevel t ht).pre.size+4+charge+leaves
  exact combined.trans ((Nat.add_le_add_right (Nat.add_le_add_right prep 3) leaves).trans (by omega))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

/-- Both augmented geometry columns come from the very same true width-bearing pre-frame. -/
theorem tapePre_width (i : Fin (fan S)) (j : WithWidths
    (S.source.StatePins S.last (S.high (offset S start t)) (fun z => (before S start t z).sites)
      (fun z => (before S start t z).edges) w 0) (new).sites w) :
    (tapePre C base t ht ports fit).eval x (i,.inl j) =
      ((widths) rfl ports fit).eval (fun z => x (z.1,.inl z.2)) (i,j) :=
  PrepBatch.batch_geo (s := shape₀) (extra := interiors S) (B := leafB) Fmt
    (priorEndpoints (S := S) (start := start) (w := w) t) ports fit ((widths) rfl ports fit) x i j

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepImage
section
/-! # Complete record images in the attained child subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort
open private oldRead newRead from OAI.Fused.W0109p1

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)
    (pre : Frame (Fin k × WithWidths Old s.sites w)
      (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))
    (x : Fin k × T.Output Old s.sites w w → Bool) (i : Fin k)

local notation3 "raw" => fun z : Fin k × WithWidths Old s.sites w => x (z.1,.inl z.2)
local notation3 "y" => pre.eval raw
local notation3 "joined" => (joint T pre).eval x

private theorem joint_eval : joined = (constants _).eval (Sum.elim x y) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x = raw :=
    funext (Frame.initial_eval _ _)
  funext z
  cases z with
  | inr b => simp [joint,constants_eval]
  | inl a =>
    cases a with
    | inl u => simp [joint,constants_eval]
    | inr v => simp [joint,constants_eval,sel]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (route : N.WireRoutes)
    (rows : Rows s N) (bound : ∀ e, route.interior e ≤ extra)
    (portID : P ↪ Fin np) (oldDummy : Fin s.edges → N.Site) (newDummy : Fin (s.subdivide extra).edges → (N.subdivide route).Site)
    (programs : Site.Programs N)
local notation3 "G" => N.subdivide route
local notation3 "next" => rows.subdivide route extra bound
local notation3 "F0" => oldFields (B := B) T prior ports fit i
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit i
local notation3 "wordPin" => siteWord (B := B) (Old := Old) (extra := extra) T i
local notation3 "hopPin" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
local notation3 "priorTape" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i

/-- The full shared pre-frame on a genuine subdivision. The inputs here are the old and
returned public endpoint directories, both physical width words, and the previously frozen
tape. The original programs and all relay equalities have their actual new sparse owner IDs. -/
theorem batch_image
    (oldReady : Represents N rows.site rows.edge oldDummy (fun z => x (i,.inl (.inl (prior z)))))
    (newReady : Represents G (next).site (next).edge newDummy (fun z => y (i,.inl (.inr (.inr z)))))
    (live : ∀ j, y (i,.inl (.inl j)) = true ↔ j ∈ Set.range (next).edge)
    (portsOK : ports.Reads N rows.site portID) (widthFit : ∀ j, ports.width j < 2^w)
    (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
    (words : ∀ v b, value (fun j => x (i,.inl (.inr (rows.site v,b,j)))) =
      if b then (programs v).program.size else (programs v).program.work)
    (before : T.schema.Image (fun z => x (i,.inr z)) (rows.site.trans Fin.valEmbedding) (fun v => (programs v).program))
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming G v < 2^w)
    (room : ∀ v, (programs v).program.size + incoming G (.inl v) < 2^w) (one : 1 < 2^w) :
    (T.append (Format.subdivision s.edges np extra w)).schema.Image
      (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) ((next).site.trans Fin.valEmbedding)
      (fun v => (subdividePrivatePrograms N route rows.edge (next).edge portID programs v).program) := by
  let full := Sum.elim x y
  have join := joint_eval T pre x
  have oldData : Views.EndpointData N F0 rows.site rows.edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints ((Nat.le_add_right s.sites _).trans fit)
      (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width N rows.site rows.edge oldDummy portID
      full oldReady portsOK.attach portsOK.size widthFit portsOK.hole
  have newData : Views.EndpointData G F1 (next).site (next).edge portID joined := by
    rw [join]
    exact TerminalCells.named_endpoints fit (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i)
      ports.host ports.width G (next).site (next).edge newDummy portID full newReady
      (fun p => (portsOK.attach p).trans ((rows.subdivide_old route extra bound _).symm)) portsOK.size widthFit portsOK.hole
  have hp (j) : joined (hopPin j) = true ↔ j ∈ Set.range (next).edge := by
    simpa only [join,hopPresent,constants_eval,Sum.elim_inl,Sum.elim_inr] using live j
  have oldBits (b : Bool) (v : N.Site) : value (joined ∘ wordPin b (rows.site v)) =
      if b then (programs v).program.size else (programs v).program.work := by
    simpa only [join,siteWord,constants_eval,Sum.elim_inl,Function.comp_def] using words v b
  have prev : (priorTape).eval joined = fun j => x (i,.inr j) := by
    funext j
    simp only [join,earlier,Frame.initial_eval,constants_eval,Sum.elim_inl]
  have priorImage : T.schema.Image ((priorTape).eval joined)
      ((rows.site.trans (F0).sites).trans Fin.valEmbedding) (fun v => (programs v).program) := by
    rw [prev]; exact before
  have h := Gates.completeTape_image rows route bound portID F0 F1 (wordPin false) (wordPin true) hopPin programs
    oldData newData oldFit newFit hp shape (fun v => oldBits false v) (fun v => oldBits true v)
    T.schema priorTape priorImage room one
  have output : (fun j => (batch T prior ports fit pre).eval x (i,.inr j)) =
      (leaf (B := B) T prior ports fit i).eval joined := funext (batch_tape T prior ports fit pre x i)
  rw [output]; exact h

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedPreRead
section
/-! # Exact sparse program image on every selected physical epoch input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

private theorem endpoints_at_names {D l d V E w : ℕ} {P K B : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) l) (p' : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p V E) (dir' : Directory p' V E) (level : l = d) (hp : HEq p p') (hd : HEq dir dir')
    (y : WorkWords.SavedPins B V E w → Bool)
    (ready : PublicEndpoints.Represents p.pack.layout dir.sites dir.cables dir.dummy (fun z => y (.inr (.inr z))))
    (live : ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir.cables) :
    PublicEndpoints.Represents p'.pack.layout dir'.sites dir'.cables dir'.dummy (fun z => y (.inr (.inr z))) ∧
      ∀ i, y (.inl i) = true ↔ i ∈ Set.range dir'.cables := by
  subst d
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  exact ⟨ready,live⟩

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
    (ports : WorkWords.Ports (portSlots S start t 0)) (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 (prettyPrint := false) "W" => (comp).widthPre rfl ports fit
local notation3 (prettyPrint := false) "input" => fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
local notation3 "shape₀" => boundaryShape S start t
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "outFmt" => ProgramSchemas.stage S start w base t 0
local notation3 "leafB" => ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

/-- The checked subdividing gate output contains exactly the raw route's occupied hops
and its true new endpoint rows. This identifies the actual leaf with its public source
before the private-program transport at that same leaf. -/
theorem pre_names (geometry : ∀ i, (fun j => x (i,.inl (.inl j))) = (c i).val.words) (i : Fin (fan S)) :
    let p := (c i).val.pack
    let route := routes deep ht c i
    let names := (c i).val.rows.siteRoutes route S.radius
    let y := fun z => (W).eval input (i,.inl z)
    PublicEndpoints.Represents (route.subdivided S.radius).layout names.site names.edge
      (RouteRows.stripeDummy p route (c i).val.rows (c i).val.dummy) (fun z => y (.inr (.inr z))) ∧
      ∀ j, y (.inl j) = true ↔ j ∈ Set.range names.edge := by
  intro p route names y
  let a := (comp).input c
  let z := (a.flat i).val
  have childEq : (fun j : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
      x (j.1,.inl (.inl j.2))) = childWords c := funext fun j => congrFun (geometry j.1) j.2
  have same : y = z.words := by
    funext j
    have hj := (comp).widthPre_geo rfl ports fit (fun u v => x (u,.inl v)) i j
    exact hj.trans ((congrArg (fun f => (comp).pre.eval f (i,j)) childEq).trans (congrFun (a.initialWords i) j))
  let original := RouteRows.initialDirectory p route (c i).val.rows (c i).val.dummy S.radius_pos
  have loc := RouteRows.actual_initial S.radius_pos z.placed (a.initialSites i) p route
    (S.start_level (offset S start t)) (a.originalPack i) (a.originalRoutes i)
  have chk := endpoints_at_names z.placed (route.initialPlacedPack S.radius_pos) z.names original
    (S.start_level (offset S start t)) loc (a.names i) z.words
    (a.flat i).property.reads.geometry.names (a.flat i).property.reads.present
  rw [same]; exact chk

variable (port : Port (fan S) P t ↪ Fin (portSlots S start t 0))
    (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
local notation3 (prettyPrint := false) "privateRows" => (comp).program.privateSiteRows port seedNum

/-- Every real named child at the first inner stage receives the complete executable
row sequence of its genuine installed program, with no geometry-specific tape input. -/
theorem tapePre_image (i : Fin (fan S))
    (geometry : ∀ j, (fun z => x (j,.inl (.inl z))) = (c j).val.words)
    (widths : ∀ v b, value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work)
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : ports.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (widthFit : ∀ j, ports.width j < 2^w) (one : 1 < 2^w)
    (oldFit : ∀ v, incoming (c i).val.pack.layout v < 2^w)
    (newFit : ∀ z, incoming ((routes deep ht c i).subdivided S.radius).layout z < 2^w)
    (room : ∀ v, (old i v).program.size + incoming ((routes deep ht c i).subdivided S.radius).layout (.inl v) < 2^w) :
    (outFmt).schema.Image (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms privateRows c old i v).program) := by
  let row := (c i).val.rows
  let rt := routes deep ht c i
  let p := (c i).val.pack
  let next := row.siteRoutes rt S.radius
  let raw := priorEndpoints (S := S) (start := start) (w := w) t
  have original : PublicEndpoints.Represents p.layout row.site row.edge (c i).val.dummy
      (fun z => x (i,.inl (.inl (raw z)))) := by
    have read : (fun z => x (i,.inl (.inl (raw z)))) =
        (fun z => (c i).val.words (.inr (.inr z))) := funext fun z => congrFun (geometry i) (raw z)
    rw [read]
    exact (c i).property.ready.names
  obtain ⟨endpoints,alive⟩ := pre_names C base t ht ports fit c x geometry i
  have img := PrepBatch.batch_image (B := leafB) (extra := interiors S) (s := shape₀) Fmt raw ports fit W x i
    p.layout (rt.routes S.radius) row (Rows.route_interior_le rt S.radius) port (c i).val.dummy
    (RouteRows.stripeDummy p rt row (c i).val.dummy) (old i)
    original endpoints alive portOK widthFit (Subdivision.Gates.siteRoutes_length rt S.radius) widths previous oldFit newFit room one
  exact (comp).installedTape_image privateRows c old i rfl (outFmt).schema
    (fun z => (tapePre C base t ht ports fit).eval x (i,.inr z)) img

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSewnSelectedAux
section
/-! # Cost of the staged private extent on the frozen terminal input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Packing Packing.CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open Packing.Inherited.FrozenTape
open scoped Classical

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (read : RouteRows.Pins Move q (d+1) V E w → Geo)
    (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ fmt.Output Geo V w w
local notation "Z" => Wires Move q d V E w b
local notation3 (prettyPrint := false) "route₀" =>
  (Retained.Terminal.route (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt).select read
local notation3 (prettyPrint := false) "width₀" =>
  Retained.Terminal.width (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt true

/-- Terminal site owners and retained extents are read from the same
augmented output, using one shared lookup for all the routed site names. -/
noncomputable def frozenPrimary : Frame Γ Z := boundFrame enum number cf route₀ width₀

local notation3 (prettyPrint := false) "primary₀" =>
  frozenPrimary (X := X) (reserve := reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "B₀" =>
  FieldExport.fields (TerminalCells.fields (Move := Move) (q := q) (d := d) (E := E) vf cf host width) p name
local notation3 (prettyPrint := false) "source₀" => stagedSource B₀ (withSewnFields primary₀)
local notation3 (prettyPrint := false) "save₀" =>
  Retained.Terminal.saved (X := X) (Geo := Geo) (reserve := reserve) (a := V) (w := w) (d := w) fmt

omit [Fintype I] in
/-- Reading the saved output needs no gates. The bound includes both the
finite-cover lookup and the incidence scan defining the private extent
after exterior sewing, charged to the actual sewn cable and port rectangle. -/
theorem frozen_staged_cost {R L : ℕ}
    (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (source₀).size + (save₀).size ≤ 433004*R*(L+1)^3 := by
  have room : C+V ≤ R := by unfold count at rows; omega
  have hr : 0<R := by omega
  have owner := owner_cost (E := E) (w := w) (Move := Move) enum number cf room hr key bits depth
  have primary := boundFrame_size enum number cf route₀ width₀
  simp only [Frame.select_size, Retained.Terminal.route_size, Retained.Terminal.width_size, zero_add] at primary
  have pc : (primary₀).size ≤ 1000*R*(L+1)^3+2 := primary.trans (Nat.add_le_add_right owner 2)
  have raw := withSewnFields_size primary₀
  have staged := staged_routing_cost (src := withSewnFields primary₀) B₀ rows word depth
  have positive : 1 ≤ R*(L+1)^3 := Nat.mul_pos hr (pow_pos (Nat.succ_pos L) 3)
  rw [Retained.Terminal.saved_size,Nat.add_zero]
  simp only [Nat.mul_assoc] at staged pc ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalDirectStagedCost
section
/-! # Gate cost of the bare frozen route used by the original-bundle sorter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Diagonal.ExternalSew FieldExport
open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork

private theorem select_id {X Y : Type} [Fintype X] [Fintype Y] (f : Frame X Y) : f.select id = f := by
  rcases f with ⟨⟨frag,wire⟩⟩
  unfold Frame.select
  congr 2
  funext i
  simp [Function.comp_apply]

variable {I X Move : Type} [Fintype I] [Fintype X] [Fintype Move]
    {q d V E C b w n reserve : ℕ} (enum : Fin q ≃ I)
    (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (fmt : Format) (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)

local notation "RoutePins" => RouteRows.Pins Move q (d+1) V E w
local notation3 (prettyPrint := false) "route" => Retained.Terminal.route (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt
local notation3 (prettyPrint := false) "extent" => Retained.Terminal.width (X:=X) (Geo:=RoutePins) (reserve:=reserve) (a:=V) (w:=w) (d:=w) fmt true
local notation3 (prettyPrint := false) "fields" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Use the raw route and extent outputs directly. Selection by identity
has no effect on wire references, including the two enumerations of the
finite route-pin rectangle. -/
theorem direct_staged_cost {R L : ℕ} (rows : 1+count V (E+p.slots) ((p.R+1)*p.sites) C ≤ R)
    (key : keyWidth q (d+1) ≤ L) (bits : b ≤ L) (word : w ≤ L) (depth : Nat.clog 2 R ≤ L) :
    (stagedSource fields (withSewnFields (boundFrame enum number cf route extent))).size ≤ 433004*R*(L+1)^3 := by
  have total := frozen_staged_cost (Move:=Move) (X:=X) (Geo:=RoutePins) (reserve:=reserve) enum number cf fmt id
    p vf host width name rows key bits word depth
  rw [Retained.Terminal.saved_size,Nat.add_zero] at total
  unfold frozenPrimary at total
  rw [select_id] at total
  exact total

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnProgramCharges
section
/-! # Charges of the actual private program after exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited InheritedBank CellSparse Crossing Shortening Diagonal.ExternalSew
open scoped Classical BigOperators

private theorem stage_blocks (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).directory.blocks = s.directory.blocks := by
  change Directory.resolvedRows s.boxes (stage s n runs).rows = Directory.resolvedRows s.boxes s.rows
  have none : Directory.resolvedRows s.boxes (runs.map (Interval.record s)) = [] := by
    apply Directory.resolvedRows_wires
    intro r hr id base count step
    obtain ⟨run,_,rfl⟩ := List.mem_map.mp hr
    cases h : run.source <;> simp [Interval.record,h]
  rw [stage_rows,Directory.resolvedRows_append,none,List.append_nil]

private theorem recordWords (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).flatMap Packet.record).length ≤ 9*runs.length := by
  induction runs with
  | nil => simp
  | cons run tail ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have n : (Packet.record (Interval.record s run)).length ≤ 9 := by
      cases h : run.source with
      | none => rw [Interval.record,h]; exact (by decide : 6 ≤ 9)
      | some j => rw [Interval.record,h]; exact le_rfl
    omega

private theorem recordGuards (s : Site) (runs : List Interval) :
    ((runs.map (Interval.record s)).map Record.guardMassBound).sum = 1024*runs.length := by
  induction runs with
  | nil => rfl
  | cons run tail ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,ih]
    cases h : run.source <;> simp [Interval.record,h,Record.guardMassBound,Nat.add_comm]

/-- Sewing adds only a bounded-size zero or equality guard per actual run;
the repeated tables and the number of factor observations stay on their original site. -/
theorem stage_charges (s : Site) (n : ℕ) (runs : List Interval) :
    (stage s n runs).staticNodes ≤ s.staticNodes+1034*runs.length ∧
      (stage s n runs).expandedLoad=s.expandedLoad+s.incoming := by
  constructor
  · have words := recordWords s runs
    simp only [Site.staticNodes,stage_blocks,stage_rows,Directory.recordNodes,Packet.fieldList,
      List.length_cons,List.flatMap_append,List.length_append,List.length_map,List.map_append,List.sum_append,
      recordGuards]
    change _ ≤ _ at words
    change _+_+_+_+_ ≤ _+1034*_
    simp only [stage]
    omega
  · simp only [Site.expandedLoad,Directory.visitCount,stage_blocks]
    change s.work+s.incoming+_=_
    omega

/-- Every emitted original-to-sewn interval owns a distinct final source lane. -/
theorem intervals_count_le {old new : ℕ} (read : Fin old → Option (Fin new)) :
    (intervals read).length ≤ old := by
  unfold intervals
  simp only [List.length_map,Finset.length_sort]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The private program charges that arrive on this network's real sewn
vertex, including the zero-clamped exterior intervals. -/
theorem sewnPrograms_charges (v : N.Site) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    result.program.staticNodes ≤ (progs v).program.staticNodes+1034*(incoming N v) ∧
      result.program.expandedLoad=(progs v).program.expandedLoad+incoming N v := by
  intro result
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  have bounds := stage_charges s.program (incoming out v) (intervals read)
  have count := intervals_count_le read
  refine ⟨bounds.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (count.trans_eq s.size)) _),?_⟩
  exact bounds.2.trans (congrArg (s.program.expandedLoad+·) s.size)

open Finset


/-- Count all the public row words and the private visits of the full staged
directory in a region, using the predecessor's true incidence widths. -/
theorem sewnPrograms_region (test : N.Site → Prop) :
    let result := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs
    localRecords out true result.fullFields.prior result.fullFields.payload test ≤
      localRecords out true progs.fullFields.prior progs.fullFields.payload test +
        1035*testedWidth (incoming N) test := by
  intro result
  have hs : testedWidth (fun v => boxCost true (result v).program.staticNodes (result v).program.expandedLoad) test ≤
      testedWidth (fun v => boxCost true (progs v).program.staticNodes (progs v).program.expandedLoad) test +
      1035*testedWidth (incoming N) test := by
    unfold testedWidth
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : test v
    · simp only [ite_eq_left hv,boxCost,recordCost,ite_true]
      have b := sewnPrograms_charges N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
      change (result v).program.staticNodes ≤ _ ∧ (result v).program.expandedLoad = _ at b
      omega
    · simp [hv]
  unfold localRecords
  rw [show ∀ a b c d extra : ℕ, a+b+c+d+extra = a+extra+b+c+d by intros; omega]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
