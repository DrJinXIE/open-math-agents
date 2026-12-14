-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0040
import OAI.Fused.W0030
import OAI.Fused.W0027a
import OAI.Computability.BorderVNP.PackedInheritedDenseValue
import OAI.Fused.W0019
import OAI.Fused.W0024
import OAI.Computability.BorderVNP.PackedInheritedFlatOrder
import OAI.Fused.B0375x1
import OAI.Fused.W0026b
import OAI.Fused.W0009
import OAI.Fused.B0349x1
import OAI.Fused.W0023
import OAI.Fused.W0007
import OAI.Fused.B0287x2
import OAI.Fused.B0364

-- SOURCE OAI.Computability.BorderVNP.PackedBankDenseRoundModels
section
/-! # Exact installed sparse sites on a normalized public crossing step

The selected stage sorts the parallel rectangular cable rows. A stage receipt
certifies their common capacity and occupied ordinals, so each child's program
retains the same incidence order on the normalized input. The physically ordered
layer, new birth programs and subsequent stable save all realize their actual
field tables on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- Reading an identically numbered public directory at an equal rectangle capacity preserves all local values. -/
theorem Site.Models.numbered {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (old : p.layout.Edge ↪ Fin m) (new : p.layout.Edge ↪ Fin n) (portID : P ↪ Fin np)
    (v : p.layout.Site) (s : Site) (hs : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (hcap : n = m) (hnum : ∀ z, (new z).val = (old z).val)
    (model : s.Models p.layout old portID v hs weight p.table) : s.Models p.layout new portID v hs weight p.table := by
  subst n
  obtain rfl : new = old := DFunLike.ext _ _ fun z => Fin.ext (hnum z)
  exact model

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (programs : ∀ i, (child i).pack.layout.Site → Site)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (values : ℕ → K)
    (models : ∀ i v, (programs i v).Models (child i).pack.layout (rows i) portID v
      (incomingChild i v) (fieldWeight values) (child i).pack.table)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot

include hcap hslot models in
/-- Parallel embedding and stable dense save preserve the child model at every physically numbered input site. -/
theorem input_models (i : Fin k) (v : (child i).pack.layout.Site) :
    (programs i v).Models s.input.layout oldRows nextPorts ⟨i,v⟩
      ((incomingChild i v).trans (s.input_incoming i v).symm) (fieldWeight values) s.input.table := by
  let t := programs i v
  have hp := Site.Models.parallelPacks (fun j => (child j).pack) rows portID i v t
    (incomingChild i v) (fieldWeight values) (models i v)
  have hin := (incomingChild i v).trans (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  have hp' := Site.Models.numbered (raw child) (parallelName rows) s.slot nextPorts ⟨i,v⟩ t hin
    (fieldWeight values) hcap hslot hp
  exact Site.Models.densePack (raw child) s.slot nextPorts ⟨i,v⟩ t hin (fieldWeight values) hp'

variable (e : PaidIdentity K D m) (q : s.Index e) (binName : ((I → Deck (d'+1)) × B) → ℕ)
    (position : e.Entry → ℕ) (paid : ∀ i, values (position i) = e.entry i)
    {ns ne : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (localChild : ∀ i v, (programs i v).Local)

local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm binName s.orient (0,false) q edgeID
local notation3 "install" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts
  (fun v => programs v.1 v.2) actualCuts

include incomingChild localChild in
/-- Finite locality of all actually installed sites in the stable public descriptor order. -/
theorem installed_local (v : (s.result e q).pack.layout.Site) : (install v).Local :=
  roundSites_local e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID) v

include hcap hslot models localChild paid in
/-- Exact physical field table at every site of the selected branch, after the
children were embedded in their actual parallel slots and sorted before crossing. -/
theorem installed_models (v : (s.result e q).pack.layout.Site) :
    let hs := roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v
    (install v).Models (s.result e q).pack.layout edgeID nextPorts v hs (fieldWeight values) (s.result e q).pack.table :=
  roundSites_models e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID)
    values paid (fun u => s.input_models rows portID hcap hslot programs incomingChild values models u.1 u.2) v

include hcap hslot models localChild paid in
/-- Saving the attained output at its stable sparse rows preserves the complete
installed programs and their physical local values for the following stage. -/
theorem installed_saved_models (v : (s.result e q).pack.layout.Site) :
    let p := (s.result e q).pack
    let saved := DirectoryCircuit.densePack p edgeID
    let hs := (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v).trans
      (dense_incoming p.layout edgeID v).symm
    (install v).Models saved.layout (CutCircuit.denseRows p.layout edgeID) nextPorts v hs (fieldWeight values) saved.table :=
  Site.Models.densePack (s.result e q).pack edgeID nextPorts v (install v) _ (fieldWeight values)
    (s.installed_models rows portID hcap hslot programs incomingChild values models e q binName position paid siteID edgeID localChild v)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateModels
section
/-! # Field models on the actual site-program lineage

The local values and the observation fibers live on the very same program.
A normalized stage installs its ordered interval rows and true birth programs.
The public rectangular row numbers preserve every child input on the next
dense save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- All physical site factors equal the contraction of their current private
programs, interpreted with the actual signed field entries. -/
def Site.Programs.FieldModels {D ne np : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (p : Pack D P bits K) (rows : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → K) : Prop :=
  ∀ v, (programs v).program.Local ∧
    (programs v).program.Models p.layout rows ports v (programs v).size (fieldWeight values) p.table

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np ns ne : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (children : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) portID (old i) values)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot
local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm seed s.orient (0,false) q edgeID
local notation3 "private₀" => s.privatePrograms e q old siteID edgeID nextPorts seed number
local notation3 "prog₀" => fun i v => (old i v).program

/-- The site belonging to the lineage object is the actual executable installed program. -/
theorem privatePrograms_installed (v : (s.result e q).pack.layout.Site) :
    (private₀ v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seed number siteID edgeID nextPorts
        (fun v => (old v.1 v.2).program) actualCuts v := by
  cases v <;> rfl

include hcap hslot paid children in
/-- Every site of this branch has its exact field model on the program whose entire
birth-to-current observation fiber is retained by the history. -/
theorem privatePrograms_models :
    Site.Programs.FieldModels (s.result e q).pack edgeID nextPorts private₀ values := by
  intro v
  have hl := s.installed_local portID prog₀ (fun i v => (old i v).size) e q seed number siteID edgeID
    (fun i v => (children i v).1) v
  have hm := s.installed_models rows portID hcap hslot prog₀ (fun i v => (old i v).size) values
    (fun i v => (children i v).2) e q seed number paid siteID edgeID (fun i v => (children i v).1) v
  cases v <;> exact ⟨hl,hm⟩

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateSave
section
/-! # Exact fields on the public saved lineage arrays

Each site's old guesses and signed observations persist in the actual saved
program. The local field model follows the very same row and port injections
as the normalized epoch, including the equality transport at its stored state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Packing Inherited

variable {D ne nf np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- The lineage program and field model survive stable saving of the actual occupied rows. -/
theorem FieldModels.densePack (model : FieldModels p edge port s values) :
    let saved := DirectoryCircuit.densePack p edge
    FieldModels saved (CutCircuit.denseRows p.layout edge) port
      (fun v => (s v).castWidth (dense_incoming p.layout edge v).symm) values := by
  intro saved v
  exact ⟨(model v).1,Site.Models.densePack p edge port v (s v).program (s v).size _ (model v).2⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized

open Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical
attribute [local instance] portFintype

section CurrentStage

variable {D m k d d' E np ns ne nf : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (port : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (site : (s.result e q).pack.layout.Site ↪ Fin ns) (edge : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (models : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) port (old i) values)

include hcap hslot paid models in
/-- The stage field model is valid for any exterior rectangle having exactly
the row ordinals assigned by parallel copy-and-port embedding. -/
theorem Stage.privatePrograms_ports (dest : Fin k × P ↪ Fin nf)
    (hc : nf = k*np) (hd : ∀ u, (dest u).val = (Parallel.portRows k port u).val) :
    Site.Programs.FieldModels (s.result e q).pack edge dest (s.privatePrograms e q old site edge dest seed number) values := by
  subst nf
  obtain rfl : dest = Parallel.portRows k port := DFunLike.ext _ _ fun u => Fin.ext (hd u)
  exact s.privatePrograms_models e q old rows port hcap hslot site edge seed number values paid models

end CurrentStage

/-- Stable saving carries every local model through the exact physical pack
equality, including a change of finite enumeration at the nested port level. -/
theorem carryPrivatePrograms_models {D d ne nf np : ℕ} {K Q I : Type} [Field K] [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (values : ℕ → K)
    (model : @Site.Programs.FieldModels D ne np K _ Q fin bits p.pack edge port old values)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    @Site.Programs.FieldModels D nf np K _ Q fin' bits saved.pack dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) values := by
  subst saved
  subst nf
  obtain rfl : fin' = fin := Subsingleton.elim _ _
  obtain rfl := eq_of_heq names
  exact Site.Programs.FieldModels.densePack p.pack edge port old values model

namespace Program

variable {D m k E nf : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
    {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := Bin) e view) (store : F.SaveNames) (directory : F.SiteRows)
    (number : e.Entry → ℕ) (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (rows : ∀ j, (view i.val (c j)).pack.layout.Edge ↪ Fin E)
    (hcap : (F.stage i c).rowCount = k*E) (hslot : ∀ z, ((F.stage i c).slot z).val = (parallelName rows z).val)
    (dest : (view (i.val+1) (F.advance i c q)).pack.layout.Edge ↪ Fin nf)
    (savedCap : nf = store.capacity i c q)
    (savedRows : HEq dest (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q)))
    (portCap : directory.nPort (i.val+1) = k*directory.nPort i.val)
    (portRows : ∀ u, (directory.ports (i.val+1) u).val = (Parallel.portRows k (directory.ports i.val) u).val)
    (values : ℕ → K) (paid : ∀ a, values (number a) = e.entry a)
    (models : ∀ j, Site.Programs.FieldModels (view i.val (c j)).pack (rows j) (directory.ports i.val) (old j) values)

include hcap hslot savedCap savedRows portCap portRows paid models in
/-- Exact local models for the very programs returned by the actual receipt's dense
save, at the public row names consumed by the next stage. -/
theorem savePrivatePrograms_models :
    Site.Programs.FieldModels (view (i.val+1) (F.advance i c q)).pack dest (directory.ports (i.val+1))
      (F.savePrivatePrograms store directory number i c q old) values := by
  let st := F.stage i c
  let edge := store.number i c q
  let newPort := directory.ports (i.val+1)
  let fresh := st.privatePrograms e q old (directory.sites i c q) edge newPort (directory.seeds i) number
  have hm := st.privatePrograms_ports e q old rows (directory.ports i.val) hcap hslot (directory.sites i c q)
    edge (directory.seeds i) number values paid models newPort portCap portRows
  exact carryPrivatePrograms_models (st.result e q) (view (i.val+1) (F.advance i c q)) edge newPort
    (store.stored i c q) fresh values hm dest savedCap savedRows

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterSiteFieldRows
section
/-! # Physical cable and port directories for field models across an epoch

The old input programs pass through the actual initial subdivisions. The
inner row certificate uses these same occupied leaf cables and the returned
outer rectangle uses its terminal cables and flattened free ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)

namespace Epoch

/-- The true occupied rows of an installed input subdivision, transported along
the original pack and realization equalities of this same physical run. -/
noncomputable def installedFieldRows (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :
    Rows ((shape t).subdivide ⌈S.budget/S.radius⌉₊) (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  exact RowTrace.sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Input, inner and return row witnesses for the exact selected outer epoch. -/
structure FieldRows where
  /-- Actual per-stage sparse names in the native normalized program. -/
  layout : E.F.SiteModelRows E.saveNames rows
  /-- The incoming named leaf's cable rectangle has exactly the subdivision capacity. -/
  inputCap : (Fin (fan S) → Admissible good t) → layout.capacity 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- Its occupied cable rows are the computed subdivision of the actual outer child. -/
  inputRows : ∀ c i z, (layout.edges 0 ((E.run c).flat i) z).val = ((E.installedFieldRows c i).edge z).val
  /-- The returned rectangle has the full terminal cable capacity. -/
  outputCap : (shape (t+1)).edges = layout.capacity S.rounds
  /-- Every true returned cable keeps the row actually stored at the attained terminal state. -/
  outputRows : ∀ c q z, ((E.rows c q).edge z).val = (layout.edges S.rounds ((E.run c).root q) z).val
  /-- The initial input ports are the external ports of the original child. -/
  inputPortCap : rows.nPort 0 = oldCap
  inputPorts : ∀ z, (rows.ports 0 z).val = (oldPort z).val
  /-- The returned port capacity is the terminal port capacity after flattening. -/
  outputPortCap : newCap = rows.nPort S.rounds
  outputPorts : ∀ z, (nextPort z).val = (Flat.portRows S.rounds (rows.ports S.rounds) z).val

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteHistoryFieldDirectories
section
/-! # Reading the actual modeled site programs as field directories

A history's edge rows, port rows, scalar dictionary, and current sparse
programs supply the field directory consumed by the packet expansion. The
flat version uses the physical port reindex of the last adaptive step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open scoped Classical

variable {D ne np : ℕ} {F : Type*} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}

/-- Form the raw-assignment directory from the current executable programs and
their proven field invariant at the actual row numbers. -/
noncomputable def ofPrograms (p : Pack D P bits F) (edges : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) : FieldSiteDirectory p.layout p.table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size
  models v := (h v).2

/-- Flattening the terminal port labels gives the same executable private
programs, with the flat port ordinals and the true flattened field tables. -/
noncomputable def ofFlatPrograms {k : ℕ} (n : ℕ) [Fintype (Port k P n)] (p : Pack D (Port k P n) (width bits k n) F)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P n ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) :
    FieldSiteDirectory (flattenPack n p).layout (flattenPack n p).table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := Flat.portRows n ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size.trans (Flat.incoming_eq n p v).symm
  models v := Site.Models.flattenPack n p edges ports v (programs v).program (programs v).size
    (fieldWeight values) (h v).2

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldDirectory
section
/-! # Actual executable field directories at the exterior-sewn terminal

The inherited original and paid programs read the old lanes reconstructed
by maximal sparse interval records. The new directory realizes the complete
fine view, interval sewing, and free-port grouping on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew FiniteDiagonal
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (loc : ∀ v, (S.site v).Local)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "source" => sewnRead N lane B gw freeLane owner aligned S.edgeID S.portID edge port

/-- Original site's private source numbering pulled back through its true
incoming-width equality. -/
noncomputable def programRead (v : N.Site) (k : Fin (S.site v).incoming) : Option (Fin (incoming out v)) :=
  source v (Fin.cast (S.incoming v) k)

local notation "read₀" => programRead N lane B gw freeLane owner aligned edge port S

/-- The current terminal program retains every original box and scalar
visit and appends the real zero/equality interval constraints for sewing. -/
noncomputable def sewnSite (v : N.Site) : Site :=
  stage (S.site v) (incoming out v) (intervals (read₀ v))

local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

include loc in
/-- At every final site, all physical staged reads lie within its own full bank. -/
theorem sewnSite_local (v : N.Site) : (site₀ v).Local :=
  stage_local (S.site v) (loc v) _ _ (intervals_cover (read₀ v))

include loc in
/-- Every actual final site's executable scalar value equals the fine-view
table with its partner wires sewn and remaining port slots grouped. -/
theorem sewnSite_models (v : N.Site) :
    (site₀ v).Models out edge port v rfl (fieldWeight S.values)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) := by
  intro z x
  let input := inputWords out edge port v z x
  have reads := sewnRead_table N lane B gw freeLane owner aligned S.edgeID S.portID edge port T v z x
  obtain ⟨physical,table⟩ := reads
  change (stage (S.site v) (incoming out v) (intervals (read₀ v))).value (fieldWeight S.values) input = _
  rw [stage_value (S.site v) (loc v) _ _ (intervals_cover (read₀ v)),table]
  refine Eq.trans ?_ (S.models v _ _)
  apply congrArg ((S.site v).value (fieldWeight S.values))
  exact funext (fun k => physical (Fin.cast (S.incoming v) k))

/-- The field raw-assignment expansion's actual exterior-sewn directory,
using the true new named sparse edge and port rows. -/
noncomputable def sewnDirectory : FieldSiteDirectory out
    (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) where
  edgeCapacity := be
  portCapacity := bp
  edgeID := edge
  portID := port
  site := site₀
  values := S.values
  incoming _ := rfl
  models := sewnSite_models N lane B gw freeLane owner aligned edge port S loc

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordImage
section
/-! # Exterior-sewn site directories from physically compiled unordered fragments

Correctness uses the actual physical rows' unique cover of the old incidence
word. The chronological order, maximal ranges, looked-up site prefixes and
numeric equality or clamp records are then all determined by the compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding
local notation "xs" => Fragment.list (raw.eval x)

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

include owned cover unique widths fit one in
/-- Every emitted byte and relocation tag agrees with the true site's canonical
sewing intervals, although the authentic input may list pieces in any order. -/
theorem tape_section : (schema n w).Section ((tape code raw col).eval x) key
    (fun v => (intervals (source v)).map (SewnField.Interval.record (prior v))) := by
  let g := sourceFrame code raw col
  let y := g.eval x
  let old := fun v => (prior v).incoming
  have oldRoom (v) : old v < 2^w := by
    have h := fit v
    change (prior v).work+old v+size v < 2^w at h
    omega
  have newRoom (v) : size v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have rawFit := Fragment.raw_fits key old size source owned cover oldRoom newRoom
  have merged := source_fragment code raw col x
  have ev : (tape code raw col).eval x = (frame n w).eval y := funext fun z => Frame.subst_eval _ _ _ z
  rw [ev]
  apply frame_section y key prior size source _ _ _ fit one
  · intro i live
    change Fragment.active ((sourceFrame code raw col).eval x ∘ Sum.inl) i = true at live
    rw [merged] at live
    change ∃ v, (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v
    rw [merged]
    exact (Fragment.maximal_active_owner_fits key old size source (raw.eval x) owned cover oldRoom newRoom i live).1
  · intro v
    change Fragment.siteRuns (key v) (Fragment.list ((sourceFrame code raw col).eval x ∘ Sum.inl)) = _
    rw [merged]
    exact Fragment.maximal_siteRuns_of_cover _ (fun a ha _ => rawFit a ha) (key v) (source v) (cover v) (unique v)
  · intro i v owner b
    change (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v at owner
    rw [merged] at owner
    exact (source_base code raw col x i (site v) b owner).trans (widths v b)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- Preserve the entire accumulated selected history and append the real sewing operands. -/
noncomputable def complete := appendFrame hist (tape code raw col)

include owned cover unique widths fit one in
/-- The jointly emitted public image agrees with the actual staged private programs. -/
theorem complete_image (before : S.Image (hist.eval x) key prior) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have added := tape_section code raw col x site prior size source owned cover unique widths fit one
  have full := appendFrame_section S (schema n w) hist (tape code raw col) x key _ _ (before.toSection S) added
  exact full.image _ _ (fun v => (stage_rows ..).symm)

/-- The predecessor is computed once and its immutable fields are wired directly to the append. -/
theorem complete_size : (complete code raw col hist).size = hist.size + (tape code raw col).size :=
  appendFrame_size _ _

private theorem cast_cover {a b next : ℕ} (h : a=b) (read : Fin b → Option (Fin next)) (runs : List SewnField.Interval)
    (cov : SewnField.Covers runs read) : SewnField.Covers runs (fun k : Fin a => read (Fin.cast h k)) := by subst b; exact cov

private theorem cast_unique {a b : ℕ} (h : a=b) (runs : List SewnField.Interval)
    (u : Fragment.UniqueCover b runs) : Fragment.UniqueCover a runs := h.symm ▸ u

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

local notation "sewn" => Network.packExternal bundle.layout gw owner
local notation "realKey" => (names.trans code).trans Fin.valEmbedding
local notation "readLane" => sewnRead N lane bundle gw freeLane owner aligned dir.edgeID dir.portID edge port
local notation "finalDir" => sewnDirectory N lane bundle gw freeLane owner aligned edge port dir loc

/-- The actual finite or signed field directory at the sewn terminal has the physically
emitted immutable row image, with the exact predecessor and successor incidence orderings. -/
theorem directory_image (before : S.Image (hist.eval x) realKey dir.site)
    (owns : ∀ a ∈ xs, ∃ v : N.Site, a.site=realKey v)
    (covers : ∀ v : N.Site, SewnField.Covers (Fragment.siteRuns (realKey v) xs) (readLane v))
    (once : ∀ v : N.Site, Fragment.UniqueCover (incoming N v) (Fragment.siteRuns (realKey v) xs))
    (reads : ∀ v b, value (fun j => x (col (names v,b,j))) = if b then (dir.site v).size else (dir.site v).work)
    (fits : ∀ v, (dir.site v).size + incoming sewn v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) realKey (finalDir).site :=
  complete_image code raw col x names dir.site (incoming sewn)
    (programRead N lane bundle gw freeLane owner aligned edge port dir) owns
    (fun v => cast_cover (dir.incoming v) (readLane v) _ (covers v))
    (fun v => cast_unique (dir.incoming v) _ (once v)) reads fits one S hist before

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileCount
section
/-! # Public row charge of the real finite candidate's sewn programs

For each site, the final incidence stage uses at most one interval for
each retained incident edge and six for each copy of an attached original
grouped word. Free and linked words are read at the true new row ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The real candidate's exterior sewing supplies a complete public
interval cover with the explicit per-site row bound. -/
theorem sewn_intervals_le (small : g ≤ link) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v) := by
  let who (a : Attached N v) (i : Fin copies) := (tm).symm (a.val.1,i)
  let perCopy (a : Attached N v) (i : Fin copies) :=
    (TileRuns.runs (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small).map (piece₀ a i)
  let chunks (a : Attached N v) := copyIntervals copies g (perCopy a)
  have covers (a : Attached N v) : Covers (chunks a)
      (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (perCopy a) fun i => tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have bounded (a : Attached N v) : (chunks a).length ≤ 6*copies := by
    rw [show (chunks a).length = ∑ i, (perCopy a i).length from copyIntervals_length _]
    calc
      _ ≤ ∑ _ : Fin copies, 6 := Finset.sum_le_sum fun i _ => by
        simpa only [perCopy,List.length_map] using (TileRuns.runs_length (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small)
      _ = 6*copies := by simp [Nat.mul_comm]
  calc
    _ ≤ Fintype.card (Incident N v) + ∑ a, (chunks a).length :=
      port_words_count N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
        oldEdge oldPort edge port v chunks covers
    _ ≤ Fintype.card (Incident N v) + ∑ _ : Attached N v, 6*copies := Nat.add_le_add_left
      (Finset.sum_le_sum fun a _ => bounded a) _
    _ = _ := by simp [Nat.mul_comm]

private theorem intervals_cast {a b c : ℕ} (h : a=b) (read : Fin b → Option (Fin c)) :
    intervals (fun k : Fin a => read (Fin.cast h k)) = intervals read := by
  subst b
  rfl

/-- The sparse physical program adds only these new descriptors to its
previous public rows, with no changes to its old ordered box visits. -/
theorem sewnSite_rows_le {F : Type*} [Field F] {T : N.Tables F} (S : FiniteDiagonal.FieldSiteDirectory N T)
    (small : g ≤ link) :
    (sewnSite N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
      edge port S v).rows.length ≤ (S.site v).rows.length +
      (Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v)) := by
  change (stage (S.site v) (incoming out v) (intervals (programRead N groupLane h.bundle (fun _ : FreeBlock R V => g)
    free owner (h.groupAligned hg room) edge port S v))).rows.length ≤ _
  rw [stage_rows,List.length_append,List.length_map]
  apply Nat.add_le_add_left
  change (intervals (fun k => sewnRead N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner
    (h.groupAligned hg room) S.edgeID S.portID edge port v (Fin.cast (S.incoming v) k))).length ≤ _
  rw [intervals_cast]
  exact sewn_intervals_le G hV count N h hg S.edgeID S.portID edge port v small

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileSourcePartition
section
/-! # The exact old-input partition of every grouped physical exterior-sewn host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open private disjoint_run from OAI.Fused.B0287x2
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The affine descriptors of one retained tile in one original copy, with the actual
post-sewing source pointer for its free, linked, or clamped lanes. -/
noncomputable def copyRoster (small : g ≤ link) (a : Attached N v) (i : Fin copies) : List Interval :=
  (TileRuns.runs (r:=r) (w:=literalWidth) ((tm).symm (a.val.1,i)) a.val.2.val hg small).map (piece₀ a i)

local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v

/-- Distinct physical source kinds inside a single copy never claim the same old lane. -/
theorem copyRoster_separate (small : g ≤ link) (a : Attached N v) (i : Fin copies) :
    (copyList small a i).Pairwise Interval.Separate := by
  let u := (tm).symm (a.val.1,i)
  let tile := a.val.2
  apply List.pairwise_map.mpr
  have nodup := (TileRuns.runs_nodup_kind (r:=r) (w:=literalWidth) u tile.val hg small).of_map TileRuns.Run.kind
  apply nodup.imp_of_mem
  intro a b ha hb ne k ka kb
  change a.first ≤ k ∧ k < a.first+a.width at ka
  change b.first ≤ k ∧ k < b.first+b.width at kb
  have sep := disjoint_run u tile hg small ha hb ne (by omega) (by omega)
  omega

/-- The complete per-site raw roster before suppression of zero-width reservations. Each
old cable appears once at this host, and each attached original tile contributes its
true per-copy descriptors with their old and new physical ordinals. -/
noncomputable def siteRoster (small : g ≤ link) : List Interval :=
  (Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v)) ++
    (Finset.univ.toList.flatMap fun a : Attached N v =>
      (copyIntervals copies g (copyList small a)).map (atOffset (portStart N oldEdge oldPort v a)))

local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

/-- The old incidence offsets of this site's entire physical descriptor roster give a
complete source map, and no two physical occurrences use the same old lane. -/
theorem siteRoster_partition (small : g ≤ link) :
    Covers (roster small) read₀ ∧ (roster small).Pairwise Interval.Separate := by
  let chunks (a : Attached N v) := copyIntervals copies g (copyList small a)
  have localCover (a : Attached N v) (i : Fin copies) := tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have words (a : Attached N v) : Covers (chunks a) (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (copyList small a) (localCover a)
  refine ⟨covers_port_words N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
    oldEdge oldPort edge port v chunks words,?_⟩
  apply port_words_separate N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v chunks
    (fun a => (words a).oldFit)
  intro a
  exact copyIntervals_separate _ (fun i => (localCover a i).oldFit)
    (fun i => copyRoster_separate G hV count N h hg oldEdge oldPort edge port v small a i)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileRoster
section
/-! # Decoding the six genuine exterior-sewing probes at an original port

Each physical copy contributes the occupied intervals of its tile, in the
tile's original order. The two old offsets are applied separately, first for
the original copy and then for its physical port inside the site's input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

/-- What one physical fragment contributes at the requested site. -/
def pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) (j : Fin n) : Option Interval :=
  if active y j then if (parse y j).site=v then some (parse y j).run else none else none

theorem siteRuns_eq_pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) :
    siteRuns v (list y) = (List.finRange n).filterMap (pick y v) := by
  rw [siteRuns,list,List.filterMap_filterMap]
  apply List.filterMap_congr
  intro j _
  cases h : active y j <;> simp [pick,h]

/-- Reading all the reserved addresses once discards only the unused suffix. -/
theorem readSlots {α : Type*} (n : ℕ) (xs : List α) (fits : xs.length≤n) :
    (List.finRange n).filterMap (fun i => xs[i.val]?) = xs := by
  induction n generalizing xs with
  | zero => have h := List.eq_nil_of_length_eq_zero (by omega : xs.length=0); subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.finRange_succ]
      rw [List.filterMap_cons_some (b:=a) (by rfl),List.filterMap_map]
      exact congrArg (a::·) (ih xs (by simpa using fits))

/-- Retaining positive members of a list after applying their true interval coordinates. -/
theorem positiveMap {α : Type*} (xs : List α) (f : α → Interval) :
    xs.filterMap (fun a => if 0<(f a).width then some (f a) else none) =
      (xs.map f).filter (fun z => decide (0<z.width)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : 0<(f a).width <;> simp [h,ih]

end Packing.SewnField.Fragment.Tile

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
open private tile_room from OAI.Fused.W0009
local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site → ℕ) (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "tile" => a.val.2
local notation "tileRows" => TileRuns.runs (r:=r) (w:=w₀) u (tile).val hg small
local notation "runspec" => TileRuns.Run R r w₀ link g u (tile).val
local notation "rangeOf" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "shiftRun" => fun q : runspec => atOffset (portStart N oldEdge oldPort v a) (atOffset (i.val*g) (rangeOf q))
local notation "itemAt" => item count u tile old hg small room
local notation "y" => (frame f (slot count old hg small room)).eval x

include cols in
/-- One addressed probe either contributes its authentic shifted interval at
the old site or contributes no output, including the tail of a padded tile. -/
theorem tile_pick (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) (j : Fin 6) :
    pick y requested (ordinal R V (u,tile,j)) =
      (tileRows[j.val]?).bind (fun q => if 0<q.width ∧ owner v=requested then some (shiftRun q) else none) := by
  let key := ordinal R V (u,tile,j)
  have sl : slot count old hg small room key = (tileRows[j.val]?).map itemAt := by
    unfold key Fragment.Tile.slot
    rw [Equiv.symm_apply_apply]
  have active := active_iff f (slot count old hg small room) x key
  rw [sl] at active
  change pick y requested key = _
  cases get : tileRows[j.val]? with
  | none =>
    rw [get] at active
    have off : Fragment.active y key = false := Bool.eq_false_iff.mpr (by simpa using active)
    simp [pick,off]
  | some q =>
    rw [get] at sl active
    have enabled : Fragment.active y key = true ↔ 0<q.width := by simpa [item] using active
    by_cases positive : 0<q.width
    · have fields := (parse_eq f (slot count old hg small room) x (by simpa using sl) (fits q positive)).trans
          (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
      simp only [pick,enabled.mpr positive,ite_true,fields,Option.bind_some,positive,true_and]
      rfl
    · have off := Bool.eq_false_iff.mpr (fun on => positive (enabled.mp on))
      simp [pick,off,positive]

include cols in
/-- All six probes at an original copy produce exactly its positive
site-local intervals. Filtering at any other site yields the empty list. -/
theorem tile_picks (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) :
    (List.finRange 6).filterMap (fun j => pick y requested (ordinal R V (u,tile,j))) =
      if owner v = requested then ((tileRows).map shiftRun).filter (fun z => decide (0<z.width)) else [] := by
  have lookup := readSlots 6 tileRows (TileRuns.runs_length (r:=r) (w:=w₀) u (tile).val hg small)
  simp_rw [tile_pick G hV count N h hg small oldEdge oldPort f x owner cols v a i fits requested]
  rw [← List.filterMap_filterMap,lookup]
  by_cases same : owner v=requested
  · simp only [same,and_true,ite_true]
    refine Eq.trans ?_ (positiveMap tileRows shiftRun)
    apply List.filterMap_congr
    intro q _
    have size : ((shiftRun) q).width=q.width := rfl
    by_cases pos : 0<q.width <;> simp [size,pos]
  · simp [same]

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnGridSourceImage
section
/-! # Exact old-lane coverage and maximal row image of the joined physical sewing operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- A gate-free join transfers the disjoint complete cover of the two mathematical
rosters to the filtered lists of actual positive descriptors at each site. -/
theorem joinFrame_cover {σ : Type} [Fintype σ] {l r w old next : ℕ}
    (a : Frame σ (Pin l w)) (b : Frame σ (Pin r w)) (x : σ → Bool) (v : ℕ)
    (xs ys : List Interval) (read : Fin old → Option (Fin next))
    (one : Covers (xs++ys) read ∧ (xs++ys).Pairwise Interval.Separate)
    (pre : (siteRuns v (list (a.eval x))).Perm (xs.filter fun p => decide (0<p.width)))
    (post : (siteRuns v (list (b.eval x))).Perm (ys.filter fun p => decide (0<p.width))) :
    let rows := siteRuns v (list ((joinFrame a b).eval x))
    Covers rows read ∧ UniqueCover old rows := by
  intro rows
  let pos := fun p : Interval => decide (0<p.width)
  have eq : rows.Perm ((xs++ys).filter pos) := by
    dsimp only [rows]
    rw [joinFrame_siteRuns,List.filter_append]
    exact pre.append post
  have cov := one.1.keep_positive
  have full : Covers rows read := by
    refine ⟨fun p hp => cov.oldFit p (eq.subset hp),fun p hp => cov.newFit p (eq.subset hp),
      fun p hp => cov.agrees p (eq.subset hp),?_⟩
    intro k
    obtain ⟨p,hp,j,hj,he⟩ := cov.covers k
    exact ⟨p,eq.symm.subset hp,j,hj,he⟩
  have sep : rows.Pairwise Interval.Separate := (eq.pairwise_iff fun h k hk hl => h k hl hk).mpr (one.2.filter _)
  exact ⟨full,full.unique_index sep⟩

end Packing.SewnField.Fragment

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

local notation "wires" => Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g)
  owner oldEdge oldPort edge port v)
local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v
local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

variable (small : blockWidth (r*n) V ≤ link)
local notation "portRows" => Finset.univ.toList.flatMap (fun a : Attached N v =>
  List.map (atOffset (portStart N oldEdge oldPort v a)) (copyIntervals copies g (copyList small a)))
local notation "positive" => (fun q : Interval => decide (0 < Interval.width q))
variable {σ : Type} [Fintype σ] {left right w : ℕ} (wireFrame : Frame σ (Fragment.Pin left w))
    (portFrame : Frame σ (Fragment.Pin right w)) (x : σ → Bool) (siteID : ℕ)
local notation "input" => Frame.eval (Fragment.joinFrame wireFrame portFrame) x
local notation "site" => Fragment.siteRuns siteID (Fragment.list input)

/-- The two physical gate images combine to give the exact set of original ordinals at
this site, with a unique physical row index for each lane. All actual source ranges fit
and agree with the true sewn map, including clamps and retained cable loops. -/
theorem joined_source_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    : Covers site read₀ ∧ Fragment.UniqueCover (incoming N v) site := by
  exact Fragment.joinFrame_cover wireFrame portFrame x siteID wires portRows read₀
    (siteRoster_partition G hV count N h hg oldEdge oldPort edge port v small) wireImage portImage

/-- The emitted maximal staging rows of this actual joined source are the canonical
intervals of the genuine exterior-sewn site map. -/
theorem joined_maximal_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    (fit : ∀ a ∈ Fragment.list input, 0 < a.run.width → a.Fits w) :
    Fragment.siteRuns siteID (Fragment.list ((Fragment.maximal (left+right) w).eval input)) = intervals read₀ := by
  have data := joined_source_image G hV count N h hg oldEdge oldPort edge port v small wireFrame portFrame x siteID wireImage portImage
  exact Fragment.maximal_siteRuns_of_cover _ fit siteID _ data.1 data.2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end
