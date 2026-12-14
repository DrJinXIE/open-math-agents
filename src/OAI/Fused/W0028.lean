-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0002
import OAI.Computability.BorderVNP.PackedHistoryNamedState
import OAI.Fused.B0350ba
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeGroupLow
import OAI.Fused.W0010
import OAI.Fused.W0004
import OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
import OAI.Fused.W0007
import OAI.Fused.B0342x0

-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedStages
section
/-!
# Installing selected physical stages on enriched public states

An admissible state may retain its full public words and sparse directories.
The geometric view of those states suffices to install the prescribed
selection. A receipt from a particular Boolean kernel supplies the same
properties for that kernel's own stage, without selecting the placement again.
Every attained histogram remains in the next source catalog after dense saving.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

/-- Quantitative and geometric consequences of the very receipt returned by
the node. Eliminating the scheduled depth equality preserves the input rows,
the particular stage and all of its successor histograms. -/
theorem receiptAt_spec (src : SourceTemplate e h H ν S) {he : old = d+2*src.word}
    {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) :
    s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
    Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧ s.RecordFactor e src.record ∧
    ∀ q : s.Index e, PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  obtain ⟨r⟩ := receipt
  exact ⟨by rw [r.trace.realizes]; rfl,fun x => by rw [r.trace.realizes]; rfl,
    ⟨r.measure⟩,r.records,r.closure⟩

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Consequences for the same stage computed on an enriched child tuple.
The destination names may be those chosen by the serializer on each branch. -/
structure InstalledStage (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j))) : Prop where
  /-- Literal selection, input cable names, placement and estimates. -/
  receipt : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s
  /-- The public input rectangle has the prescribed size. -/
  capacity : s.rowCount = dir.rows
  /-- The input row of every occupied cable is preserved. -/
  slots : ∀ x, (s.slot x).val = (dir.number x).val
  /-- Measured shortening on the actual selected step. -/
  measure : Nonempty (Stage.Measurements s hk H ν (p.pattern i).mean (p.pattern i).motion)
  /-- Local record growth on each attainable histogram. -/
  records : s.RecordFactor e (p.pattern i).record
  /-- The actual dense cable order stays in the successor catalog. -/
  saved : ∀ (q : s.Index e) (rows : ℕ) (slot : (s.result e q).pack.layout.Edge ↪ Fin rows),
    PlacedAt (p.catalog (i.val+1)) h ((s.result e q).dense slot)

/-- Recover every geometric stage property directly from a supplied physical
receipt. The stage can be the particular one produced by the named kernel. -/
theorem installed_of_receipt (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)))
    (r : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s) :
    p.InstalledStage last high view hk i c sel dir s := by
  obtain ⟨capacity,slots,measure,records,closed⟩ := (p.pattern i).receiptAt_spec r
  refine ⟨r,capacity,slots,measure,records,?_⟩
  intro q rows slot
  rw [p.next i]
  exact placedAt_dense _ (closed q) slot

/-- Install prescribed circuit selections and original cable slots for every
tuple of enriched admissible states of the finite source schedule. -/
theorem enrichedStages
    (floors : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (ready : ∀ (i : Fin b) (c : A i.val), PlacedAt (p.catalog i.val) h (view i.val c))
    (sel : ∀ (i : Fin b) (c : Fin k → A i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : ∀ (i : Fin b) (c : Fin k → A i.val), CableSlots (raw fun j => view i.val (c j))) :
    ∃ stage : ∀ (i : Fin b) (c : Fin k → A i.val),
        Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)),
      ∀ i c, p.InstalledStage last high view hk i c (sel i c) (dir i c) (stage i c) := by
  have run (i : Fin b) (c : Fin k → A i.val) : ∃ s, p.InstalledStage last high view hk i c (sel i c) (dir i c) s := by
    obtain ⟨s,_,_,_,⟨r,_⟩,_⟩ := (p.pattern i).installAt (p.stepDepth last high i) (floors i) hk
      (fun j => view i.val (c j)) (fun j => ready i (c j)) (sel i c) (dir i c)
    exact ⟨s,p.installed_of_receipt last high view hk i c (sel i c) (dir i c) s r⟩
  choose stage receipt using run
  exact ⟨stage,receipt⟩

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The sparse destination cables used by the actual named save satisfy the
full directory contract for enriched execution and physical record replay. -/
noncomputable def savedDirectory : (program e stage room kernel names extra closed).SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (names i c q).cables
  stored := fun _ _ _ => rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedRecordClosure
section
/-!
# Per-tile record bounds for named dense saves

The installed histogram determines the prior and payload fields of its
successor before any program-wide traversal is chosen. Sorting the result
under the actual destination cable names preserves these fields and their
charges on each tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Packing
open scoped Classical BorderVNP.Epoch.Cube

namespace Stage

variable {D m k d d' V E C : ℕ} [NeZero D] {K : Type*} [Field K]
    {B P : Type} [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m) (hist : s.Index e) (dir : Directory (s.result e hist) V E)

/-- The record fields actually sewn from the children and saved under the
selected destination cable directory. -/
noncomputable def namedSaveFields (data : ∀ i, RecordData (child i).pack.layout) :
    RecordData ((s.result e hist).dense dir.cables).pack.layout where
  prior := s.resultPrior e hist (fun i => (data i).prior)
  payload := s.resultPayload e hist (fun i => (data i).payload)

/-- Both record modes preserve the stage's factor under its named dense save.
The bound holds for the specific sewn fields, including every retained prior
record and private payload charged by the selected histogram. -/
theorem namedSaveFields_within (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (data : ∀ i, RecordData (child i).pack.layout) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin ((s.result e hist).dense dir.cables) (s.namedSaveFields e hist dir data) ex (C*k*T) := by
  let out := s.result e hist
  let prior := s.resultPrior e hist (fun i => (data i).prior)
  let payload := s.resultPayload e hist (fun i => (data i).payload)
  have bounded := cert hist ex (fun i => (data i).prior) (fun i => (data i).payload) (T-1) (fun i t => by
    have ht := old i t
    change localRecords (child i).pack.layout ex _ _ (fun v => productAddress d ((child i).site v) = t) ≤ T-1
    omega)
  have hc : C*k*(1+(T-1)) = C*k*T := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have ht := old ⟨0,hk⟩ 1
      have : 1+(T-1) = T := by omega
      rw [this]
  intro t
  let test (v : out.pack.layout.Site) := productAddress d' (out.site v) = t
  have he := Names.localRecords_denseLayout out.pack.layout dir.cables ex prior payload test
  exact (congrArg (1+·) he).le.trans ((bounded t).trans_eq hc)

/-- Existence form of the local record invariant for arbitrary admissible
children and the literal destination directory selected at this histogram. -/
theorem namedSave_records (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ)
    (old : ∀ i, ∃ data, RecordsWithin (child i) data ex T) :
    ∃ data, RecordsWithin ((s.result e hist).dense dir.cables) data ex (C*k*T) := by
  choose data within using old
  exact ⟨_,s.namedSaveFields_within e hist dir cert ex T data within⟩

end Stage

/-- Expanded records over the true product tiles pay for every occupied cable
bit. This bound applies also to uncharged and zero-width cables. -/
theorem widths_of_recordsWithin {D lev cap : ℕ} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K I lev) (data : RecordData p.pack.layout)
    (within : RecordsWithin p data true cap) :
    (∑ c, p.pack.layout.width c) ≤ Fintype.card (I → Deck (lev+1))*cap :=
  PublicCapacity.totalWidth_le_records p.pack.layout (fun v => productAddress lev (p.site v))
    data.prior data.payload cap fun t => (Nat.le_add_left _ 1).trans (within t)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTraversalLow
section
/-! # Original geometry through the complete native field traversal

Every actual private role trace preserves the packed words below its subtotal.
The complete owned-group program writes the physical vertex count at frame
slot 46. The preceding fixed deck installer writes above the entire input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Frame)
open private low_banks from OAI.Computability.BorderVNP.FiniteEvaluatorCubeGroupLow
open private setup_transfer from OAI.Fused.W0010
open private detOfUnsigned from OAI.Fused.B0323x1

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- Every returning traversal retains all original geometry below its local
subtotal, except the genuine final store of the vertex count. -/
theorem native_return_low (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  let J (mem : Memory w) := ∀ a < actual, mem a=original a
  obtain ⟨H,_,_,before,finish⟩ := native_return_induction P J (fun _ _ => rfl)
    (fun v _ _ _ _ _ own same cur prep role old a low => (role_low P v own same cur prep role a low).trans (old a low)) run
  intro a low distinct
  rw [finish]
  exact (publishVertexCount_other _ _ _ _ distinct).trans (before a low)

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

include P in
/-- The original geometric word is unchanged through both the fixed table
initializer and the entire variable-length private traversal on every return. -/
theorem install_groups_low
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  obtain ⟨_,_,u,start,_,_,installed,⟨groups⟩,_,same⟩ := install_groups_sound P table f fresh place address wide fields run
  have across := native_return_low (setup_transfer P same) groups.runs
  obtain ⟨low,pack,single⟩ := low_banks P
  have stopLe : stop ≤ fresh := (le_max_left ..).trans place
  have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have room : (pub 0).val+112 ≤ fresh := by
    change readings pub 0+112 ≤ fresh
    rw [P.seed.frame]
    exact P.allocation.frame.trans (pack.trans (single.trans (baseLe.trans stopLe)))
  obtain ⟨_,_,_,boot,_,_,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original room address wide fields
  obtain ⟨_,_,rfl⟩ := installed.unique_of_deterministic (detOfUnsigned _ (CubeConstants.install_unsigned _).1) boot
  intro a ha ne
  exact (across a ha ne).trans (keep a (ha.trans_le (low.trans (pack.trans (single.trans (baseLe.trans stopLe))))))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSupplementRows
section
/-! # Charging the actual supplemental list to distinct retained birth boxes

Every marked source in the final cell's stable list was an immutable one-copy
factor in an original birth site. Its equality costs one sparse row, regardless
of multiplicity. A second contribution of one row per original description
pins its unused suffix. Both fit in the actual public record load of the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Shortening CellSparse Inherited
open scoped Classical

private theorem factor_pos (f : Factor) : 0 < (Packet.factor f).length := by
  cases f <;> simp [Packet.factor]

private theorem payload_length (fs : List Factor) : fs.length ≤ (fs.flatMap Packet.factor).length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have hh := factor_pos f
    omega

/-- Retention changes neither the ordering nor the bytes of any immutable private
one-copy table. -/
theorem retention_boxes {a s : Site} (p : a.Retention s) : s.boxes = a.boxes := by
  induction p with
  | refl => rfl
  | layer prev cuts read cover ih => exact ih
  | forced prev read ih => exact ih

/-- One body containing the staged factors pays for all of its weighted source
rows and its private suffix record. -/
theorem source_count_le_static {s : Site} (body original : List Factor)
    (one : s.boxes = [body]) (stored : original.length ≤ body.length) :
    count original+1 ≤ s.staticNodes := by
  have hc := BottomGridBank.count_le_length original
  have hp := payload_length body
  have hh : body.length+1 ≤ (Packet.fieldList (Packet.fieldList Packet.factor) s.boxes).length := by
    rw [one]
    simp [Packet.fieldList] at *
    omega
  unfold Site.staticNodes
  omega

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (program : N.Site → Site)
variable (host : J ↪ N.Site) (bundle : J → Bundle) (c : ℕ)

omit [Fintype J] in
/-- The actual supplemental row count of any stable owner sublist is bounded by the
installed local history budget. Every participating fine host occurs once. -/
theorem supplemental_rows_le (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c)
    (source : ∀ j ∈ origins, ∃ (birth : Site) (body : List Factor), Nonempty (birth.Retention (program (host j))) ∧
      birth.boxes = [body] ∧ (bundle j).factors.length ≤ body.length) :
    ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length ≤
      localRecords N false (fun v => (program v).staticNodes) (fun v => (program v).expandedLoad)
        (fun v => cell v = c) := by
  let f := fun j => count (bundle j).factors+1
  have countRows : ((origins.map bundle).map (fun b => count b.factors)).sum + (origins.map bundle).length =
      (origins.map f).sum := by
    have eq (xs : List J) : ((xs.map bundle).map (fun b => count b.factors)).sum + (xs.map bundle).length =
        (xs.map f).sum := by
      induction xs with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons] at *
        dsimp only [f] at *
        omega
    exact eq origins
  rw [countRows,← List.sum_toFinset f nd]
  let weight := fun v => if cell v = c then boxCost false (program v).staticNodes (program v).expandedLoad else 0
  have each (j) (hj : j ∈ origins.toFinset) : f j ≤ weight (host j) := by
    have hm := List.mem_toFinset.mp hj
    obtain ⟨birth,body,⟨r⟩,hb,hs⟩ := source j hm
    have h := source_count_le_static body (bundle j).factors ((retention_boxes r).trans hb) hs
    simp only [weight,owned j hm,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact h.trans (Nat.le_add_right _ _)
  have sub := Finset.sum_le_sum each
  rw [← Finset.sum_map origins.toFinset host weight] at sub
  have full := sub.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  apply full.trans
  unfold localRecords
  have first : (∑ v, weight v) = testedWidth (fun v => boxCost false (program v).staticNodes (program v).expandedLoad)
      (fun v => cell v = c) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : cell v = c <;> simp [weight,h]
  rw [first]
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

omit [Fintype P] in
/-- The sparse use bits of the actual sorted cell list, with no density
requirement on that sublist, fit inside its local expanded site storage. -/
theorem supplemental_uses_le {s : ℕ} (siteID : N.Site ↪ Fin s)
    (operands : RetainedOperands N cell program siteID host bundle)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (origins : List J) (nd : origins.Nodup) (owned : ∀ j ∈ origins, cell (host j) = c) :
    ((origins.map bundle).map Bundle.useBits).sum ≤ CellAddresses.siteSize N cell c (fun v => (program v).size) := by
  let f := fun j => (bundle j).useBits
  have h := owned_report_le N cell program siteID host bundle operands c cap stride
  simp only [List.map_map]
  change (origins.map f).sum ≤ _
  rw [← List.sum_toFinset f nd]
  let p := fun j => cell (host j) = c
  have member : ∀ j ∈ origins.toFinset, p j := fun j h => owned j (List.mem_toFinset.mp h)
  rw [← Finset.sum_subtype_of_mem f member]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (h.1.trans h.2)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileRouteSources
section
/-! # Routing sources at the end of the finite processor's actual profile prefix

The copied positive header and the public geometry do not alter the original processor
inputs or broadcast fields. The finite pin initializer writes the prescribed substituted
bank. All 112 ordinary and extended frame fields are read back on this same return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit
open private PinClear.read from OAI.Fused.B0325

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "f" => Wiring.transferFrame G u header dst
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "guess" => Pins.extendGuess (noPin G u ib hb sb)

set_option maxRecDepth 4000 in
/-- Obtain the public input tape, actual substitution, broadcast pointer tuple and all
112 scalar fields from the real wide-copy execution and its returning geometry memory. -/
theorem FrontReceipt.route_sources {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {bits : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mac bank (processorMemory fields w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(loc).count ≤ fresh) :
    ProfileRouteInputs fields f pub guess z.val.2.2 ∧
    (∀ i : Fin 31, z.val.2.2 ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, z.val.2.2 ((pub 0).val+31+i.val) = extension i) := by
  obtain ⟨snap,hs,ready,saved,step,read,_,_,_,core,extended,_,low⟩ := receipt.source
  have binary := (G.broadcast_input u Fin.elim0 ext ib hb sb header dst snap.mem snap.input snap.fit).1
  have copy := ((readBroadcast_test f pub mac _ _ snap.frame snap.fit binary).sound read).2.2
  change readings saved = (f).copied (readings snap.mem) (f).header at copy
  have start : (fields).header.length ≤ (pub 0).val := by
    rw [Pins.ProcessorFields.header_length]
    have stride : (loc).stride = (f).stride := by
      dsimp [Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride,Wiring.pinLayout,Wiring.transferFrame]; omega
    rw [stride]; exact snap.fit.input
  have physical : (fields).ContainsInput saved := by
    intro i hi
    have before : i < (f).dst := by change i < dst; omega
    exact (Fin.ext ((congrFun copy i).trans ((f).copied_before _ _ i before))).trans (snap.input i hi)
  have frame : (f).At (readings pub) (readings saved) := copy.symm ▸ (f).copied_image snap.fit snap.frame _
  have separated : Pins.Separated loc := by
    constructor <;> intro x hx y hy <;> simp_all [Pins.Layout.active,Wiring.pinLayout]
  have inClear : PinClear loc 0 (fields).header.length := ⟨Or.inl (by change 0+_ ≤ ib; omega),Or.inl (by change 0+_ ≤ hb; omega)⟩
  have clear : PinClear loc (pub 0).val 112 := ⟨Or.inl (frameEnd.trans indexStart),Or.inl (frameEnd.trans liveStart)⟩
  have endAddr : (pub 0).val+112 ≤ fresh := frameEnd.trans (indexStart.trans ((Nat.le_add_right ..).trans endBank))
  have input := profileRouteInputs_of_prepared physical frame separated inClear clear
    (start.trans ((Nat.le_add_right ..).trans endAddr)) endAddr endBank low
  have keep (i : ℕ) (hi : i<112) : z.val.2.2 ((pub 0).val+i) = saved ((pub 0).val+i) :=
    (low _ ((Nat.add_lt_add_left hi _).trans_le endAddr)).trans (PinClear.read clear guess saved i hi)
  exact ⟨input,fun i => (keep i.val (by have := i.isLt; omega)).trans (core i),fun i => by
    simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using extended i)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridCompactRead
section
/-! # Native repeated bottom-bank addresses read the actual conditioned seed factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries Inherited BottomGridBank
open scoped Classical
variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
    (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
    (pack : (N.cellNetwork cell position).ChannelPacking src dst H) (hidden : ∀ i, N.InsideAssignment cell i)
    (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
    {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (c : C)
local notation "G" => grouped (H := H) (src := src) (dst := dst) N cell position width owner

omit [Fintype Q] in
/-- The guarded one-copy test in the native compact fine bank checks precisely
the Boolean base factors on the chosen hidden and exposed grid words. -/
theorem finePass_cellRead (rules : ∀ v, Rule N v) (a x) :
    finePass N cell edgeID portID c (fun v => rules v.val)
      ((guessedWords N cell c edgeID).symm (hidden c))
      ((suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c a x)) ↔
      ∀ v, cellRead cell position hidden pack (baseTable rules) c v a x = true := by
  let bits := physicalBits cell position hidden pack edgeID portID c a x
  let bank (j : ℕ) := if h : j < stride N cell c then bits ⟨j,h⟩ else false
  have hb (i : Fin (stride N cell c)) : bank (0+i.val) = bits i := by simp [bank,i.isLt]
  apply forall_congr'
  intro v
  let baseRules (v : N.Site) : Rule N v := .truth (rules v).base
  have hr := accepts_cellRead cell position hidden pack edgeID portID baseRules c v a x bank 0 0 hb
  change (rules v.val).base (fun l => bits (GridBoxes.lane N cell c edgeID portID v l)) = true ↔ _
  change (rules v.val).base (fun l => bank (0+(GridBoxes.lane N cell c edgeID portID v l).val)) =
    cellRead cell position hidden pack (baseTable rules) c v a x at hr
  simp only [hb] at hr
  exact (congrArg (· = true) hr).to_iff

/-- The grouped word's true argument lane is read at each exposed fine input. -/
abbrev argumentWords (x : ∀ p : {p : A // owner p = c}, Fin (width p.val) → Bool)
    (p : {p : P // cell (N.attach p) = c}) (_ : Fin 1) : Bool :=
  x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2

/-- On an actual one-copy grouped input, the fine address lookup is exactly
the inverse of the compact supplied-word encoding. -/
theorem supplied_pull (a : Incident G c → Fin H → Bool) (x : ∀ p : Attached G c, Fin (width p.val) → Bool) :
    (fun k => inputWords G channelID groupID c a x
      (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c k)) =
    (suppliedWords N cell c edgeID portID).symm
      (publicWords cell position pack c a (argumentWords N cell width owner lane aligned c x)) := by
  apply (suppliedWords N cell c edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change inputWords G channelID groupID c a x
    (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID c
      (suppliedOrdinal N cell c edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u with
  | inl e => exact inputWords_wire G channelID groupID c a x _ _
  | inr p => exact inputWords_port G channelID groupID c a x _ _

open private slice_words from OAI.Fused.W0010

/-- Each copy of the real wide grouped input reads the true compact boundary
vector of its own seed-grid term. -/
theorem copy_supplied_pull (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID c copies
      (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i =
    (suppliedWords N cell c edgeID portID).symm (publicWords cell position pack c
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k))))) := by
  unfold scalarFine
  rw [slice_words]
  exact supplied_pull N cell position pack width owner lane aligned edgeID portID channelID groupID c _ _

omit [Fintype P] in
/-- The public grouped padding check sees the original unused directed cable
lanes of the copy and tests each at its true address. -/
theorem copy_publicPad (copies : ℕ) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G copies) c → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) c, Fin (copies*width p.val) → Bool) :
    publicPad N cell position pack width owner channelID groupID c
      (scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID c copies
        (inputWords (BottomRepeat.wide G copies) channelID groupID c a x) i) ↔
      padOK pack c (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N cell width owner lane aligned c
        (fun p k => x p (finProdFinEquiv (i,k)))) := by
  rw [slice_words]
  simp only [publicPad,padOK,inputWords_wire]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedFiber
section
/-! # Observation fibers of unlinked weighted original boxes

The positive native observation sequence has one physical work assignment for
each passing fine-wire tuple. The equivalence exposes the exact canonical
completion and its prescribed selected bits at all physical copy offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private checked_lane from OAI.Fused.B0375x0

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

set_option maxHeartbeats 450000 in
/-- Passing original guesses are precisely the inputs yielding the actual positive
native observation sequence. The inverse decodes just the fine-wire prefix of
each original copy. -/
noncomputable def weightedFiberEquiv :
    {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)} ≃
      (state).Fiber input (List.replicate (copies*(box).length) (false,none)) := by
  let uses (g : Fin copies → Fin (s).guessed → Bool) (i : Fin copies) := select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  let ok := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport hf hc input
  have decode (g : Fin copies → Fin (s).guessed → Bool) :
      (s).decodeWork copies (E g).val = g :=
    (s).decode_checked copies (fine₀ input) (slice₀ input) (uses g) g
  have passing (w : (state).Fiber input (List.replicate (copies*(box).length) (false,none))) :
      (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w.val ∧
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ ((s).decodeWork copies w.val i) (fine₀ input i) := by
    apply (ok w.val).mp
    exact congrArg Option.isSome w.property
  refine ⟨fun g => ⟨(E g.val).val,?_⟩,fun w => ⟨(s).decodeWork copies w.val,(passing w).2⟩,
    fun g => Subtype.ext (decode g.val),?_⟩
  · apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    apply (ok (E g.val).val).mpr
    exact ⟨(E g.val).property,g.property.1,fun i =>
      (congrArg (fun h => pass₀ (h i) (fine₀ input i)) (decode g.val)).mpr (g.property.2 i)⟩
  · intro w
    apply Subtype.ext
    let good := (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses
    let w' : {work // good work} := ⟨w.val,(passing w).1⟩
    exact congrArg (fun q : {work // good work} => q.val) (E.apply_symm_apply w')

set_option maxHeartbeats 450000 in
/-- Every represented private work bit belongs to the actual one-copy completion
of its fine guesses, the packed input and the selected report values. -/
theorem weightedFiber_lane (g : {g : Fin copies → Fin (guessedSize N cell v) → Bool //
      (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (g i) (fine₀ input i)})
    (i : Fin copies) (k : Fin (s).stride) :
    ((weightedFiberEquiv N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      rules copies capFine capReport hf hc input g).val) (finProdFinEquiv (i,k)) =
      (s).complete (g.val i) (fine₀ input i) (slice₀ input i) (select₀ (g.val i) (fine₀ input i)) k :=
  checked_lane (s) copies (fine₀ input) (slice₀ input) (fun i => select₀ (g.val i) (fine₀ input i)) g.val i k

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
