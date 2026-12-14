-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0212
import OAI.Fused.B0360
import OAI.Fused.W0041
import OAI.Fused.B0256
import OAI.Fused.W0033
import OAI.Fused.W0034b
import OAI.Fused.W0011
import OAI.Computability.BorderVNP.DiagonalExternalFragmentPadding
import OAI.Fused.B0371x1b
import OAI.Fused.B0346
import OAI.Fused.W0010
import Mathlib.Order.Preorder.Finite
import OAI.Fused.B0338
import OAI.Fused.W0036
import OAI.Fused.B0321x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalPassGuard
section
/-! # Native zero-padding and original site checks for a physical cube path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries
open scoped Classical BigOperators

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} {Param Gadget : Type*}
    [Fintype Cell] [DecidableEq Cell] (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (ports : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The two real endpoint pins on all padded physical slots, including
every unused slot of the common packet capacity. -/
def Path.Pins (a : Path N cell n d blocks b h K s) : Prop :=
  ∀ i ∉ Set.range slot, readEnd a.2.1 a.2.2.1 false i = false ∧ readEnd a.2.1 a.2.2.1 true i = false

/-- The physical path's tagged guard consists exactly of all native
padding pins and all original site checks. Each selected cube table
address is a passing scalar occurrence, irrespective of its field value. -/
theorem pathTag_nonzero_iff (a : Path N cell n d blocks b h K s) :
    pathTag N cell slot tags ports pos a ≠ 0 ↔ Path.Pins N cell slot a ∧
      ∀ v, tags v (pathEdges slot a v) (fun p => ports p.val) ≠ 0 := by
  unfold pathTag globalEntry
  have cubes : ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
      (packetTables (fun p => gadget (Param:=Param) (pos i p)) D (a.2.2.2.1 i))
      (a.2.2.2.2 i) (a.2.2.1 i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact WithZero.coe_ne_zero
  rw [mul_ne_zero_iff]
  refine (and_iff_left cubes).trans ?_
  unfold host
  split_ifs with pad
  · change (∏ c, ∏ v : {v : N.Site // cell v=c}, _) ≠ 0 ↔ _
    constructor
    · intro nz
      refine ⟨pad,fun v => ?_⟩
      have hc := Finset.prod_ne_zero_iff.mp nz (cell v) (Finset.mem_univ _)
      exact Finset.prod_ne_zero_iff.mp hc ⟨v,rfl⟩ (Finset.mem_univ _)
    · rintro ⟨_,sites⟩
      exact Finset.prod_ne_zero_iff.mpr fun c _ => Finset.prod_ne_zero_iff.mpr fun v _ => sites v.val
  · exact ⟨fun h => (h rfl).elim,fun h => (pad h.1).elim⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedLeafPayload
section
/-! # Scalar counts on the equality subdivisions actually installed by an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open private sameStorage from OAI.Fused.B0300x5

variable {D k exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param] {bits : P → ℕ}

/-- Cast both a tagged site and its actual record fields along the same equality
of layouts. The scalar charge is unchanged at the corresponding physical box. -/
theorem PayloadBound.sameLayout {α : Type*} (net : α → Network D P bits) {a b : α} (eq : a = b)
    (t : Tracked Team Param Gadget exp (net a)) (data : RecordData (net a))
    (h : PayloadBound t.tags data.payload) :
    PayloadBound ((sameStorage (congrArg net eq)).tracked t).tags
      (cast (congrArg (fun a => RecordData (net a)) eq) data).payload := by
  subst b
  exact h.stored (Storage.id _)

/-- The old site factors keep their own scalar payload. Every new equality
site has value zero or one and therefore carries zero scalar occurrences. -/
theorem PayloadBound.subdivision {N : Network D P bits} (t : Tracked Team Param Gadget exp N)
    (routes : N.WireRoutes) (data : RecordData N) (h : PayloadBound t.tags data.payload) :
    PayloadBound (t.subdivide routes).tags (Sum.elim data.payload (fun _ => 0)) := by
  classical
  intro v z x g
  rcases v with old | new
  · exact h old _ _ g
  · change (counters (if _ then 1 else (0 : Entry Param Gadget))).2 g ≤ 0
    split <;> rfl

namespace EnrichedSiteReplay

open PackedHistoryCircuit.Normalized

universe u

variable {m d : ℕ} [NeZero D] {K : Type} [Field K] [Fintype P]
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  {A : ℕ → Type u} {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- The conditioned tag table and payload map travel through precisely the
same original-pack equality, geodesic equality subdivision and leaf-state save. -/
theorem installed_payloadBound (fields : ∀ i, RecordData (input i).layout)
    (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (h : PayloadBound t.tags (fields i).payload) :
    PayloadBound (installed run i t).tags ((run.initialSites i).installedData (run.inputFields fields i)).payload := by
  let d := run.initialSites i
  let moved := (sameStorage (congrArg Pack.layout (run.originalPack i).symm)).tracked t
  let r := d.routes.routes S.radius
  have original := h.sameLayout (fun p : Pack D P bits K => p.layout) (run.originalPack i).symm t (fields i)
  have subdiv := original.subdivision moved r (run.inputFields fields i)
  let data : RecordData (d.pack.layout.subdivide r) :=
    ⟨Sum.elim (run.inputFields fields i).prior (fun _ => 0),Sum.elim (run.inputFields fields i).payload (fun _ => 0)⟩
  exact subdiv.sameLayout (fun p => p.pack.layout) d.realizes.symm (moved.subdivide r) data

end EnrichedSiteReplay
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReplayPayload
section
/-! # Scalar occurrence budgets through actual enriched dense program histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u}
  {view : S.GeometricView d P bits A} {F : S.EnrichedProgram d view}

omit [NeZero D] [Field K] in
private theorem save_payload {Q I : Type} [Fintype I] {n cap : ℕ} {widths : Q → ℕ}
    (p z : PlacedPack D Q widths K I n) (number : p.pack.layout.Edge ↪ Fin cap)
    (eq : z = p.dense number) (t : Tracked Team Param Gadget exp p.pack.layout)
    (r : RecordData p.pack.layout) (bound : PayloadBound t.tags r.payload) :
    let save : Storage p.pack.layout z.pack.layout := by rw [eq]; exact Storage.dense _ number
    PayloadBound (save.tracked t).tags
      (transferData eq.symm (⟨r.prior,r.payload⟩ : RecordData (p.dense number).pack.layout)).payload := by
  subst z
  exact bound.stored (Storage.dense _ number)

variable (save : F.SaveNames) (y : e.Entry → E)
  (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

omit [Fintype P] in
/-- Record fields and tagged entries are saved using the same physical dense
cable numbering and the same attained profile. -/
theorem move_payloadBound {j : ℕ} (hj : j < S.rounds) (c : Fin S.fanIn → A j)
    (tags : ∀ i, Tracked Team Param Gadget exp (view j (c i)).pack.layout)
    (r : ∀ i, RecordData (view j (c i)).pack.layout) (q : (F.stage ⟨j,hj⟩ c).Index e)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) :
    PayloadBound (((storage save) ⟨j,hj⟩ c q).tracked
      (DenseReplay.stageOutput (F.stage ⟨j,hj⟩ c) tags e y hy pos q)).tags (F.saveData save ⟨j,hj⟩ c q r).payload := by
  let i : Fin S.rounds := ⟨j,hj⟩
  let s := F.stage i c
  let raw : RecordData (s.result e q).pack.layout :=
    ⟨s.resultPrior e q (fun h => (r h).prior),s.resultPayload e q (fun h => (r h).payload)⟩
  have stage := DenseReplay.stageOutput_payloadBound s tags e y hy pos q (fun h => (r h).payload) old
  exact save_payload (s.result e q) (view (j+1) (F.advance i c q)) (save.number i c q)
    (save.stored i c q) (DenseReplay.stageOutput s tags e y hy pos q) raw stage

/-- Enumerate the original team positions as in the nested tagged replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port S.fanIn Team n) := Replay.batchFinite S.fanIn Team n

omit [Fintype P] in
/-- Through the complete nested tree, the conditioned specialized tags on every
actual stored history obey the very `F.replayRecords` payload at that history. -/
theorem replay_payloadBound (n : ℕ) (hn : n ≤ S.rounds) (flat : Fin (S.fanIn^n) → A 0)
    (tags : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (r : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, PayloadBound (tags i).tags (r i).payload) (q : F.FlatHist n hn flat) :
    PayloadBound (Replay.publicReplay F.system (fun j a => (view j a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hn _ (Replay.flatInputs _ n flat tags) q).tags
      (F.replayRecords save n hn flat r q).payload := by
  induction n with
  | zero => exact old 0
  | succ n ih =>
    let hj := Nat.lt_of_succ_le hn
    let sub (j : Fin S.fanIn) (x : Fin (S.fanIn^n)) := flat (copyIndex S.fanIn n (j,x))
    let c (j : Fin S.fanIn) := (F.system.layer n).state
      ((F.system.histories n hj.le (leavesEquiv S.fanIn _ n (sub j))).term (q.1 j))
    let tr (j : Fin S.fanIn) := Replay.publicReplay F.system (fun l a => (view l a).pack.layout)
      (DenseReplay.move F y hy pos (storage save)) n hj.le _
      (Replay.flatInputs _ n (sub j) (fun x => tags (copyIndex S.fanIn n (j,x)))) (q.1 j)
    let recs (j : Fin S.fanIn) := F.replayRecords save n hj.le (sub j) (fun x => r (copyIndex S.fanIn n (j,x))) (q.1 j)
    have bounds (j) : PayloadBound (tr j).tags (recs j).payload :=
      ih hj.le (sub j) (fun x => tags (copyIndex S.fanIn n (j,x))) (fun x => r (copyIndex S.fanIn n (j,x)))
        (fun x => old _) (q.1 j)
    exact move_payloadBound (F := F) save y hy pos hj c tr recs q.2 bounds

variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Flattening the external port labels does not alter the scalar counts at an
internal site. The attained specialized site term is charged to its own stored
record map from the enriched program. -/
theorem term_payloadBound (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)
    (r : ∀ i, RecordData (input i).layout) (old : ∀ i, PayloadBound (t i).tags (r i).payload)
    (q : F.Hist run.flat) :
    PayloadBound (term run save y hy pos t q).tags (run.recordFields r save q).payload := by
  have result := replay_payloadBound save y hy pos S.rounds le_rfl run.flat (fun i => installed run i (t i))
    (fun i => (run.initialSites i).installedData (run.inputFields r i)) (fun i => installed_payloadBound run r i (t i) (old i)) q
  exact fun v z x g => result v z _ g

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentEndData
section
/-! # The true supplied bits indexed by the numeric fragment operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Inherited Cube.Physical
open private supplied_at delivered from OAI.Fused.W0041
open private ordinal_val from OAI.Fused.B0357
open scoped Classical

variable {D C m n : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

/-- The total numeric reader used by the fragment producer agrees with the
typed final-cell operand on its actual cell and slot range. -/
noncomputable def endData (c k : ℕ) : Bool :=
  if hc : c<C then
    let v : Fin C := ⟨c,hc⟩
    if hk : k<suppliedSize N cell v then Placement.endSupply N cell v edgeID portID ports ends ⟨k,hk⟩ else false
  else false

theorem endData_at (c : Fin C) (k : Fin (suppliedSize N cell c)) :
    endData N cell edgeID portID ports ends c.val k.val = Placement.endSupply N cell c edgeID portID ports ends k := by
  simp [endData,c.isLt,k.isLt]

/-- The canonical endpoint value may differ at the two ends of a crossing. -/
theorem endData_endpoint (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    endData N cell edgeID portID ports ends (endpointCell N cell side e).val
      (endpointRow N cell edgeID portID side e+j.val) = ends side ⟨e,j⟩ := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := supplied_at N cell c edgeID portID ports ends u j
  have off := ordinal_val N cell edgeID portID c u j
  change (suppliedOrdinal N cell c edgeID portID u j).val = endpointRow N cell edgeID portID side e+j.val at off
  rw [←off,endData_at,h]
  change ends (decide (cell (N.src e.val) ≠ endpointCell N cell side e)) ⟨e,j⟩ = ends side ⟨e,j⟩
  cases side <;> simp [endpointCell,e.property]

variable {R V g : ℕ} (G : Network D (FreeBlock R V) (fun _ => g)) (atCell : G.Site → Fin C)
    (ei : G.Edge ↪ Fin m) (pi : FreeBlock R V ↪ Fin n) {lp : ℕ → ℕ × ℕ}
    (place : LivePlacement G atCell ei pi lp)

include place in
/-- The receiver slot of a grouped word is the true typed evaluator ordinal. -/
theorem placedOrdinal (c : Fin C) (p : {p : FreeBlock R V // atCell (G.attach p) = c}) (j : Fin g) :
    laneAddress lp ⟨p.val,j⟩ = (c.val,(suppliedOrdinal G atCell c ei pi (.inr p) j).val) := by
  rcases p with ⟨p,h⟩
  subst c
  change ((lp _).1,(lp _).2+j.val) = _
  rw [place p]
  exact Prod.ext rfl (ordinal_val G atCell ei pi (atCell (G.attach p)) (.inr ⟨p,rfl⟩) j).symm

include place in
/-- The physical address of every grouped lane reads the indicated external bit. -/
theorem endData_group (input : Ports (fun _ : FreeBlock R V => g)) (routed : Bool → LiveBit G atCell → Bool)
    (a : Σ _ : FreeBlock R V, Fin g) :
    let pos := laneAddress lp a
    endData G atCell ei pi input routed pos.1 pos.2 = input a.1 a.2 := by
  rcases a with ⟨p,j⟩
  intro pos
  have addr := placedOrdinal G atCell ei pi place (atCell (G.attach p)) ⟨p,rfl⟩ j
  change endData _ _ _ _ _ _ (laneAddress lp ⟨p,j⟩).1 (laneAddress lp ⟨p,j⟩).2 = _
  rw [addr,endData_at]
  exact supplied_at G atCell (atCell (G.attach p)) ei pi input routed (.inr ⟨p,rfl⟩) j

/-- Every finite supplied index is a lane of exactly the type used by the
physical translator, independent of which finite enumeration is synthesized. -/
theorem suppliedOrdinal_surj {A : Type} (loc : N.Site → A) (c : A) (k : Fin (suppliedSize N loc c)) :
    ∃ (u : Supplied N loc c) (j : Fin (suppliedWidth N loc c u)), suppliedOrdinal N loc c edgeID portID u j = k := by
  let ord := CellSlabs.ordinal (suppliedRow N loc c edgeID portID) (suppliedWidth N loc c)
  exact ⟨(ord.symm k).1,(ord.symm k).2,ord.apply_symm_apply k⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentValues
section
/-! # Full restored evaluator bank and report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

/-- The decoder copies the original report suffix after restoring all logical slots. -/
theorem expand_append_tail (width : ℕ) (tail : List Bool) (pos : ℕ) (ss : List Span) :
    expand width tail pos ss = expand width [] pos ss ++ tail := by
  induction ss generalizing pos with
  | nil => simp [expand]
  | cons s ss ih => simp [expand,ih,List.append_assoc]

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited BorderVNP.Cube
open Cube.Physical RoutingISA.SparseExterior
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    {l : HostScatter.Layout} {mem : ℕ → ℕ} (rows : CableRows N cell edgeID portID l mem)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l mem supplied (Layout.directory dir pp lp)

include rows place counts privateAfter in
/-- At every typed ordinal, restored bits give the true evaluator's external
argument with distinct routed crossing ends and zero in unused grouped lanes. -/
theorem expand_endSupply_bit (c : Fin C) (tail : List Bool) (k : Fin (suppliedSize N cell c))
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    (expand (supplied c.val) tail 0 (spans quads data c.val))[k.val]? =
      some (Placement.endSupply N cell c edgeID portID bank ends k) := by
  obtain ⟨u,j,rfl⟩ := suppliedOrdinal_surj N edgeID portID cell c k
  rw [← endData_at]
  rcases u with u | p
  · exact expand_boundary_lane_read rows supplied _ data c u j tail order
  · let a : Σ _ : FreeBlock R V, Fin g := ⟨p.val,j⟩
    let pos := laneAddress lp a
    let k := suppliedOrdinal N cell c edgeID portID (.inr p) j
    have addr := placedOrdinal N cell edgeID portID place c p j
    change laneAddress lp a = (c.val,k.val) at addr
    by_cases h : a ∈ Set.range (freeLane hg room)
    · obtain ⟨z,hz⟩ := h
      have read := expand_free_lane_read (entries := entries) (desc := desc) hg room pp lp supplied
        (live_base_fits N cell edgeID portID place supplied counts) l mem data z tail
      dsimp only at read
      rw [hz,addr] at read
      exact read order
    · have read := expand_unused_lane (desc := desc) N cell edgeID portID rows hg room pp lp place supplied
        counts privateAfter data tail a h
      dsimp only at read
      rw [addr] at read
      have b := endData_group N cell edgeID portID place bank ends a
      change (data) (laneAddress lp a).1 (laneAddress lp a).2 = (bank) a.1 a.2 at b
      rw [addr] at b
      have zero : (bank) a.1 a.2 = false := Function.extend_apply' _ _ _ h
      exact (read order).trans (congrArg some (b.trans zero).symm)

include rows place counts privateAfter in
/-- Exact payload seen by the private field evaluator after sparse decoding,
including its original full report tail. -/
theorem expand_endSupply (c : Fin C) (tail : List Bool)
    (order : Ordered (supplied c.val) 0 (spans quads data c.val)) :
    expand (supplied c.val) tail 0 (spans quads data c.val) =
      List.ofFn (Placement.endSupply N cell c edgeID portID bank ends) ++ tail := by
  rw [expand_append_tail]
  apply congrArg (· ++ tail)
  have hn := expand_length [] (spans quads data c.val) order
  simp only [Nat.zero_add,List.length_nil,Nat.add_zero] at hn
  replace hn := hn.trans (counts c)
  apply List.ext_getElem (by simpa only [List.length_ofFn] using hn)
  intro i hi hbound
  let j : Fin (suppliedSize N cell c) := ⟨i,hi.trans_eq hn⟩
  have h := expand_endSupply_bit (desc := desc) N cell edgeID portID rows hg room pp lp supplied place
    counts privateAfter input ends c [] j order
  exact (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)).trans (List.getElem_ofFn ..).symm

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentSourceWords
section
/-! # Reading the actual sparse source operands in the receiving team's memory

The physical directory uses one absolute source pointer per interval. Crossing
bits at that pointer must be the selected end of the routed assignment; the
two free fields must be the actual substituted bit and programmed literal.
Each owner only reads the spans of its assigned cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory BorderVNP.Cube Cube.Physical
open RoutingISA RoutingISA.SparseExterior VPVNP.BurstRAM
open scoped Classical

variable {D R r w link V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

/-- Physical source-word readback at the actual owner of each cell. Only bits
present in the chronological fragment stream require a memory read. -/
structure SourceWords (mem : Fin C → ℕ → ℕ) : Prop where
  crossing : ∀ (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)),
    let c := endpointCell N cell side e
    mem c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) = (ends side ⟨e,j⟩).toNat
  free : ∀ z : FreePort R r w,
    let a := freeLane hg room z
    let c := cell (N.attach a.1)
    mem c (origin+c.val*stride+(laneAddress lp a).2) = (input z).toNat

local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends

/-- Protected subsequent stores transport true source readbacks without
requiring any protected address in another team's memory. -/
theorem SourceWords.protected {before after : Fin C → ℕ → ℕ}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends before)
    (placement : LivePlacement N cell edgeID portID lp)
    (keep : ∀ c, ∀ j < suppliedSize N cell c, after c (origin+c.val*stride+j) = before c (origin+c.val*stride+j)) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends after := by
  constructor
  · intro side e j c
    let k := endpointRow N cell edgeID portID side e
    have hk : k+j.val < suppliedSize N cell c :=
      (Nat.add_lt_add_left j.isLt _).trans_le (endpointRow_fits N cell edgeID portID side e)
    have move := keep c (k+j.val) hk
    rw [←Nat.add_assoc] at move
    exact move.trans (words.crossing side e j)
  · intro z a c
    have addr := placedOrdinal N cell edgeID portID placement c ⟨a.1,rfl⟩ a.2
    have fit : (laneAddress lp a).2 < suppliedSize N cell c := by rw [addr]; exact Fin.isLt _
    exact (keep c _ fit).trans (words.free z)

variable {W entries desc : ℕ} (pp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (placement : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    {l : HostScatter.Layout} {geo : ℕ → ℕ} (rows : CableRows N cell edgeID portID l geo)
    (bases : ∀ c : Fin C, geo (l.cells+2*c.val+1) = origin+c.val*stride)
    {actual : Fin C → Memory W}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => readings (actual c)))

local notation "dir" => freeDirectory R r w link V g entries desc
local notation "quads" => stream l geo supplied (Layout.directory dir pp lp)

include rows placement counts privateAfter bases words in
/-- Every physical source word in a selected cell's span list contains the
Boolean bit of that cell's canonical supplied evaluator operand. -/
theorem spans_source_reads (c : Fin C) : ∀ s ∈ spans quads data c.val, s.Reads (actual c) := by
  intro s mems
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mems
  obtain ⟨hit,own⟩ := List.mem_filter.mp mq
  have hc : q.cell = c.val := of_decide_eq_true own
  apply Quad.span_reads
  intro j
  have cross (side : Bool) (inPass : q ∈ (List.range l.count).filterMap (cable l geo side)) :
      (actual c (q.source+j.val)).val = ((data) q.cell (q.start+j.val)).toNat := by
    obtain ⟨k,hk,source⟩ := List.mem_filterMap.mp inPass
    obtain ⟨e,_,_,eq⟩ := (cable_some_iff rows (List.mem_range.mp hk) side q).mp source
    subst q
    let v := endpointCell N cell side e
    have name : v = c := Fin.ext hc
    subst c
    change readings (actual v) (geo (l.cells+2*v.val+1)+endpointRow N cell edgeID portID side e+j.val) =
      ((data) v.val (endpointRow N cell edgeID portID side e+j.val)).toNat
    rw [bases]
    exact (words.crossing side e j).trans (congrArg Bool.toNat (endData_endpoint N cell edgeID portID bank ends side e j).symm)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h | h
    · exact cross false h
    · exact cross true h
  · let base := fun c => geo (l.cells+2*c+1)
    have loc := (stream_located l geo supplied (Layout.directory dir pp lp) q (List.mem_append_right _ h)).2
    obtain ⟨z,address⟩ := (liveQuads_atBit_iff hg room pp lp supplied base privateAfter
      (live_base_fits N cell edgeID portID placement supplied counts) (q.atBit j)).mp
      ⟨q,(show q ∈ liveQuads (dir) pp lp supplied base from h),j,rfl⟩
    let a := freeLane hg room z
    let v := cell (N.attach a.1)
    have owner := congrArg Prod.fst address
    have disp := congrArg Prod.snd address
    change (lp (a.1.1.val*V+a.1.2.val)).1 = q.cell at owner
    change (laneAddress lp a).2 = q.start+j.val at disp
    have hv := congrArg Prod.fst (placement a.1)
    change (lp (a.1.1.val*V+a.1.2.val)).1 = v.val at hv
    have hcell := Fin.ext ((hv.symm.trans owner).trans hc)
    have atBit := endData_group N cell edgeID portID placement bank ends a
    rw [address] at atBit
    change (data) q.cell (q.start+j.val) = (bank) a.1 a.2 at atBit
    have bit := fillFree_read hg room input (fun _ => false) z
    change (bank) a.1 a.2 = input z at bit
    rw [atBit,bit,loc,hc,bases,Nat.add_assoc,←disp,←hcell]
    exact words.free z

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentPublishedReads
section
/-! # All sparse source reads of the actual native fragment emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.SparseExterior Cube.Physical

variable {D R r w link V g m n C entries desc W : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (head base : ℕ) (old : Memory W) (geo : ℕ → ℕ) (actual : Fin C → Memory W)
    (hg : 0<g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (place : LivePlacement N cell edgeID portID lp)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "f" => FragmentRows.Layout.fromFrame head geo
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Layout.directory dir pp lp))

include place in
/-- The canonical per-cell source operand proof for the exact stream read
by the actual native emitter from the published seven-word delivery directory. -/
theorem published_span_reads (c : Fin C)
    (rows : CableRows N cell edgeID portID (f).host geo)
    (counts : ∀ v : Fin C, geo ((f).supplied+v.val) = suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, geo ((f).supplied+(pp j.val).1) ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, geo ((f).host.cells+2*v.val+1) = origin+v.val*stride)
    (read : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^W)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^W)
    (ptr : geo (head+8)=published (head+8)) (num : geo (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → geo addr=published addr) :
    ∀ s ∈ spans ((f).stream geo) data c.val, s.Reads (actual c) := by
  rw [FragmentRows.stream_from_published old head base dir pp lp geo original apart rowRoom words ptr num kept]
  exact spans_source_reads N cell edgeID portID hg room lp origin stride input ends pp
    (fun v => geo ((f).supplied+v)) place counts privateAfter rows bases read c

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentHostWords
section
/-! # End-bank reads at the canonical supplied addresses of each native host owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM
open private ordinal_val from OAI.Fused.B0357

variable {D C m n M dim d blocks b h K s W : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (il : NativeIntervals.Layout)
    (ord : N.CrossingEdge cell ≃ Fin M) (row : Fin M ↪o Fin il.count)
    (label : Fin C → Label (dim+1) d) (axis : Fin (dim+1)) (group : Fin d → Team) (num : Team ↪ ℕ)
    (pub : Team → Arg → Word W) (initial : Team → Memory W) (origin stride : ℕ)

/-- The native chooser, bin scan, cell owner and actual host cable rows used
by the source readback. There are no assumptions on the values at the written
crossing-word destinations. -/
structure HostTables (before scan : Team → ℕ → ℕ) (hz : d^(dim+1)=il.alphabet) : Prop where
  resident : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (scan t) (readings (initial t)) dim d blocks b h K s
  physical : ∀ t, PhysicalRows N cell il (before t) ord row Fin.valEmbedding label (productCode dim d il.alphabet hz)
  image : ∀ t, il.Image (before t) il.count (scan t)
  teamID : ∀ t, (hostLayout pub initial t).team = num t
  cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*c.val) = num (group (label c axis))
  cables : ∀ t, CableRows N cell edgeID portID (hostLayout pub initial t) (readings (initial t))
  rowID : ∀ e, (row (ord e)).val = (edgeID e.val).val
  bases : ∀ t (c : Fin C), readings (initial t) ((hostLayout pub initial t).cells+2*c.val+1) = origin+c.val*stride
  room : ∀ c, suppliedSize N cell c ≤ stride

variable {before scan : Team → ℕ → ℕ} {hz : d^(dim+1)=il.alphabet}
    (tab : HostTables (blocks := blocks) (b := b) (h := h) (K := K) (s := s)
      N cell edgeID portID il ord row label axis group num pub initial origin stride before scan hz)
    {single : SingleSlot dim d blocks (h*b) → Bool} {ends : Packet dim d blocks → Ends dim → Fin (h*b) → Bool}
    (banks : EndBanks axis group (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- The per-cell natural-word memory after the native owner has scattered its
packet and singleton bits, before writing the compact bundle and control rows. -/
def hostWords (c : Fin C) : ℕ → ℕ :=
  let t := group (label c axis)
  let l := hostLayout pub initial t
  l.prefix (readings (initial t)) l.count

include tab banks in
/-- The actual owner's host image contains the selected `readEnd` of the physical
packet assignment at the correct directed supplied-word address. -/
theorem host_crossing_word (side : Bool) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let c := endpointCell N cell side e
    let slot := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    hostWords label axis group pub initial c (origin+c.val*stride+endpointRow N cell edgeID portID side e+j.val) =
      (readEnd single ends side slot).toNat := by
  intro c slot
  let t := group (label c axis)
  have owners : endOwner axis group side slot.1 = t := by
    have pair := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
    change slot.1 = _ at pair
    unfold endOwner
    rw [pair]
    cases side <;> rfl
  let l := hostLayout pub initial t
  let u : Boundary N cell c := ⟨e,by cases side; exact Or.inl rfl; exact Or.inr rfl⟩
  have h := crossing_after_host (pub := pub) (initial := initial) (number := num) (cells := Fin.valEmbedding)
    cap e j side tab.resident tab.physical tab.image tab.teamID tab.cellOwner
    (fun t => separate_destinations (tab.cables t) origin stride (tab.bases t) tab.room) banks
  dsimp only at h
  change (hostLayout pub initial (endOwner axis group side slot.1)).prefix
    (readings (initial (endOwner axis group side slot.1))) (hostLayout pub initial (endOwner axis group side slot.1)).count
    ((hostLayout pub initial (endOwner axis group side slot.1)).dest (readings (initial (endOwner axis group side slot.1)))
      (row (ord e)).val side+j.val) = _ at h
  rw [owners] at h
  have dest := chosen_dest_lane (tab.cables t) ord row tab.rowID c u side rfl j
  rw [tab.bases t c] at dest
  have idx := ordinal_val N cell edgeID portID c (.inl u) j
  change (suppliedOrdinal N cell c edgeID portID (.inl u) j).val =
    endpointRow N cell edgeID portID side e+j.val at idx
  rw [idx,←Nat.add_assoc] at dest
  change l.prefix (readings (initial t)) l.count (l.dest (readings (initial t)) (row (ord e)).val side+j.val) = _ at h
  change l.prefix (readings (initial t)) l.count _ = _
  rw [←dest]
  exact h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCommonRows
section
/-! # The common physical rank of a crossing edge in every native team's scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

/-- Every increasing enumeration of the same physical addresses gives the
same dense rank to each occupied edge, including the empty rectangle. -/
theorem ordered_rows_unique {E : Type*} {M K : ℕ} (o p : E ≃ Fin M) (r s : Fin M ↪o Fin K)
    (atEdge : ∀ e, r (o e) = s (p e)) : o = p ∧ r = s := by
  let f := o.symm.trans p
  have atRank (i : Fin M) : r i = s (f i) := by simpa [f] using atEdge (o.symm i)
  have mono : StrictMono f := fun i j h => s.lt_iff_lt.mp ((atRank i).symm ▸ (atRank j).symm ▸ r.strictMono h)
  have same := mono.eq_id
  constructor
  · apply Equiv.ext
    intro e
    have hit := congrFun same (o e)
    simpa [f] using hit.symm
  · apply RelEmbedding.ext
    intro i
    simpa only [congrFun same i, id_eq] using atRank i

/-- Use one chosen increasing physical numbering in all team-specific native
host readbacks, preserving every team's individual intermediate memory. -/
theorem common_ordered_rows {E Team : Type*} [Fintype E] {K : ℕ} (addr : E ↪ Fin K)
    (check : Team → (E ≃ Fin (Fintype.card E)) → (Fin (Fintype.card E) ↪o Fin K) → Prop)
    (found : ∀ t, ∃ o r, (∀ e, r (o e) = addr e) ∧ check t o r) :
    ∃ o r, (∀ e, r (o e) = addr e) ∧ ∀ t, check t o r := by
  obtain ⟨o,r,hr⟩ := exists_ordered_rows addr
  refine ⟨o,r,hr,?_⟩
  intro t
  obtain ⟨p,s,hs,checked⟩ := found t
  obtain ⟨rfl,rfl⟩ := ordered_rows_unique o p r s fun e => (hr e).trans (hs e).symm
  exact checked

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentWidthAgreement
section
/-! # The same native pair-width column at every original team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Crossing Physical
open private pairCode_eq from OAI.Fused.B0266x0

/-- Each numeric word of the full native width rectangle is the address
of a true pair of product labels, including the zero-width bins. -/
theorem product_pair_exists {dim d z k : ℕ} (hz : d^(dim+1)=z) (hk : k<z^2) :
    ∃ u, pairCode (productCode dim d z hz) u = k := by
  let key : Fin (z*z) := ⟨k,by rwa [←pow_two]⟩
  let p : Fin z × Fin z := finProdFinEquiv.symm key
  let code : Label (dim+1) d ≃ Fin z := finFunctionFinEquiv.trans (finCongr hz)
  refine ⟨(code.symm p.1, code.symm p.2),?_⟩
  rw [pairCode_eq]
  change (finProdFinEquiv (code (code.symm p.1),code (code.symm p.2))).val = k
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply key)

/-- Two native scans with the same physical edge ranks and labels agree
throughout the complete numeric width array, even when their intermediate
memories and sparse row directories differ. -/
theorem PhysicalRows.same_widths {D M dim d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : Layout} {ord : N.CrossingEdge cell ≃ Fin M}
    {r s : Fin M ↪o Fin l.count} {ca cb : Cell ↪ ℕ} {label : Cell → Label (dim+1) d}
    {hz : d^(dim+1)=l.alphabet} {before before' after after' : ℕ → ℕ}
    (a : PhysicalRows N cell l before ord r ca label (productCode dim d l.alphabet hz))
    (b : PhysicalRows N cell l before' ord s cb label (productCode dim d l.alphabet hz))
    (im : l.Image before l.count after) (im' : l.Image before' l.count after')
    (k : ℕ) (hk : k<l.alphabet^2) : after (l.widths+k) = after' (l.widths+k) := by
  obtain ⟨u,rfl⟩ := product_pair_exists hz hk
  exact (a.image_load im u).trans (b.image_load im' u).symm

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCellRoster
section
/-! # Physical ownership of the cell dispatch rows through private packet preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM Evaluator TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The team and row count come from the live frame. Each first word of a
three-word call row holds the original placement's owner at that global ordinal. -/
structure OwnerTable (pub : Arg → Word w) (m : Memory w) (f : Frame) (owner : ℕ → ℕ) : Prop where
  /-- All three scalar fields of the native directory. -/
  frame : Frame.ofMemory pub m = f
  /-- Its physically stored owner column. -/
  atRow : ∀ i < f.count, readings m (f.address i) = owner i

variable {m mt : Memory w} {f : Frame} {owner : ℕ → ℕ}

/-- A writer preserving the three scalars and first word of each call row
preserves the entire owner table. -/
theorem OwnerTable.kept (old : OwnerTable pub m f owner)
    (fields : ∀ k ∈ [0,14,15], mt ((pub 0).val+k)=m ((pub 0).val+k))
    (keep : ∀ i < f.count, mt (f.address i)=m (f.address i)) : OwnerTable pub mt f owner := by
  constructor
  · rw [←old.frame]
    simp only [Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fields 0 (by decide),
      fields 14 (by decide),fields 15 (by decide)]
  · intro i hi
    change (mt (f.address i)).val=_
    rw [keep i hi]; exact old.atRow i hi

/-- The native seven-word task builder emits the true owner column, including
every row assigned to a different team and each cell with no private boxes. -/
theorem ownerTable_published (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ)
    (fp : (pub 0).val=l.frame) (fields : l.Fields src) (room : l.Room src w)
    (image : readings m=l.published src) : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src) := by
  refine ⟨dispatch_frame l src pub m fp fields room image,?_⟩
  intro i hi
  have addr : (Frame.mk l.team l.calls l.cells).address i=l.call i := by
    simp [Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  rw [addr,image,l.published_owner src room hi]

/-- Patching the four descriptor triples and merged count of each owned cell
retains the complete global dispatch directory. The native geometry's sorted
markers and the reserved merged-count interval give both write footprints. -/
theorem ownerTable_supplemented {Site : Type} (rows : CellControlRows.Layout) (src : ℕ → ℕ)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fp : (pub 0).val=rows.frame) (fields : rows.toLayout.Fields src) (room : rows.toLayout.Room src w)
    (image : readings m=rows.toLayout.published src)
    (span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (low : rows.frame+16 ≤ rows.sorted ∧ rows.frame+16 ≤ rows.merged)
    (high : rows.sorted+rows.padded ≤ rows.calls ∧ rows.merged+rows.cells ≤ rows.calls) :
    let owned := produced rows src placed geom extra
    let count := rows.before src rows.cells
    OwnerTable pub (written m (fun i => (owned i).cell) count)
      ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner src) := by
  intro owned count
  have original := ownerTable_published rows.toLayout src fp fields room image
  apply original.kept
  · intro k hk
    have small : k < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned j).layout.tail at tail
    change _ ≠ (owned j).layout.merged ∧ (_ < (owned j).layout.tail ∨ _)
    rw [fp]; exact ⟨by omega,Or.inl (by omega)⟩
  · intro i _
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    have bound := (global_spec rows.toLayout src hj).1
    obtain ⟨merged,_,endTail,_⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change (owned j).layout.tail+12 < rows.sorted+rows.padded at endTail
    change i*3+rows.calls ≠ (owned j).layout.merged ∧ (_ ∨ (owned j).layout.tail+12 ≤ i*3+rows.calls)
    exact ⟨by omega,Or.inr (by omega)⟩

/-- Every genuine sparse serializer return preserves the real call header and
owner words using its actual three write regions. -/
theorem OwnerTable.sparse (old : OwnerTable pub m f owner) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j))
    {s : Bank w} (r : Returns SparseExterior.prepare pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,next,run,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s m l owned fp
    loaded frame header initial safe
  have output := (r.property.unique_of_deterministic SparseExterior.ordinary.1 run).2.2
  rw [output]
  have keep (a : ℕ) (clear : ∀ j < l.count, (owned j).Outside l j a) : next a=m a := by
    apply Fin.ext
    change readings next a=readings m a
    rw [effect]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a fun j _ hj => clear j hj
  exact old.kept (fun k hk => keep _ (fp ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)

/-- The final real typed serializer leaves exactly the dispatch owner roster
given by the preceding physical writers. -/
theorem OwnerTable.typed {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {n : ℕ}
    (old : OwnerTable pub m f owner) (rows : TypedRowsAt gen n pub m)
    {s : Bank w} (r : Returns TypedBatch.entry pub mac s m) : OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  rw [(r.property.unique_of_deterministic (by decide) run).2.2]
  obtain ⟨frame,keep⟩ := rows.control.survives
  rw [old.frame] at keep
  refine ⟨frame.trans old.frame,fun i hi => ?_⟩
  change (TypedBatch.written m rows.tasks rows.count (f.address i)).val=_
  rw [keep i hi]; exact old.atRow i hi

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end
