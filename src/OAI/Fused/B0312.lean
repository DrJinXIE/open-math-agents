-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0278x0
import OAI.Fused.B0293x2
import OAI.Fused.B0285x1
import OAI.Fused.B0301x2
import OAI.Fused.B0236x0
import OAI.Fused.B0135
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Fused.B0292x1
import OAI.Fused.B0300x0
import OAI.Fused.B0306
import OAI.Fused.B0234
import OAI.Fused.B0292x0
import OAI.Fused.B0267

-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTeam
section
/-!
# Native signed value of the typed cell-preparation and dispatch stage

The physical task table names the public and delivered source intervals. The team
constructs every packet, writes the returned pointer and length, and only then calls
its private machine on those words. The canonical trace prefix is unique and positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CellSparse
open CompactMachine (CellInput)

/-- This stage physically prepares the typed packets and executes the owner-indexed calls. -/
def runCells : Code := .seq entry callOwnedCells

/-- All writes avoid the frame fields and the owner column of every call row. -/
structure ControlLayout {w : ℕ} (pub : Arg → Word w) (m : Memory w) (tasks : ℕ → Task)
    (count : ℕ) : Prop where
  /-- The team number and both call-table fields survive preparation. -/
  frame : ∀ j < count, ∀ k ∈ [0,14,15], (tasks j).Outside w ((pub 0).val+k)
  /-- Every recorded cell owner survives preparation. -/
  owners : ∀ j < count, ∀ i < (Frame.ofMemory pub m).count, (tasks j).Outside w ((Frame.ofMemory pub m).address i)

/-- The canonical directory still has its original team, base, count and owners. -/
theorem ControlLayout.survives {w : ℕ} {pub : Arg → Word w} {m : Memory w} {tasks : ℕ → Task} {count : ℕ}
    (h : ControlLayout pub m tasks count) :
    Frame.ofMemory pub (written m tasks count) = Frame.ofMemory pub m ∧
    ∀ i < (Frame.ofMemory pub m).count,
      written m tasks count ((Frame.ofMemory pub m).address i) = m ((Frame.ofMemory pub m).address i) := by
  have field (k : ℕ) (hk : k ∈ [0,14,15]) : written m tasks count ((pub 0).val+k) = m ((pub 0).val+k) :=
    preserve m tasks (i := 0) (Nat.zero_le _) _ (fun j _ hj => h.frame j hj k hk)
  constructor
  · simp only [Frame.ofMemory,show written m tasks count (pub 0).val = m (pub 0).val from field 0 (by simp),
      field 14 (by simp),field 15 (by simp)]
  · intro i hi
    exact preserve m tasks (i := 0) (Nat.zero_le _) _ (fun j _ hj => h.owners j hj i hi)

/-- Real pointer publication plus the compact argument relation for every owned cell. -/
structure PlacedRows {w : ℕ} (pub : Arg → Word w) (m : Memory w) (tasks : ℕ → Task)
    (count n : ℕ) (cells : ℕ → CellInput) : Prop where
  /-- An owned call row receives one task's actual pointer and word count. -/
  task : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val = (Frame.ofMemory pub m).team →
    ∃ j < count, (tasks j).callRow = (Frame.ofMemory pub m).address i ∧
      (tasks j).cell.payload = Packet.input (cells i).directory (cells i).privateWires (cells i).external
  /-- Each actual task obeys the square-root burst cap. -/
  cap : ∀ j < count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)

/-- The generator's semantic input determined by a physically placed set of sources. -/
def cellInput {Site : Type} (p : CellPacket.Placed Site) : CellInput :=
  ⟨p.directory,p.privateWires,p.external⟩

/-- When the owned task rows name their corresponding placed sources, their packet
contents follow from the actual chunk plan, including the original opaque site boxes. -/
theorem PlacedRows.of_placed {Site : Type} {w count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (placed : ℕ → CellPacket.Placed Site)
    (row : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ j < count, (tasks j).callRow = (Frame.ofMemory pub m).address i ∧ (tasks j).cell = (placed i).task)
    (cap : ∀ j < count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) :
    PlacedRows pub m tasks count n (fun i => cellInput (placed i)) := by
  refine ⟨?_,cap⟩
  intro i hi own
  obtain ⟨j,hj,address,task⟩ := row i hi own
  refine ⟨j,hj,address,?_⟩
  rw [task]
  exact (placed i).payload

/-- After all preparation tasks, every owned row points to its complete actual packet. -/
theorem PlacedRows.arguments {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ j < count, (tasks j).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ i < f.count, (mt (f.address i)).val = f.team →
      (mt (f.address i+1)).val + (mt (f.address i+2)).val ≤ 2^w ∧
      (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) ∧
      TeamRAM.previous mt (f.burst mt i) =
        CompactFrame.pack w (Packet.input (cells i).directory (cells i).privateWires (cells i).external) := by
  intro f mt i hi own
  have owner := control.survives.2
  obtain ⟨j,hj,row,payload⟩ := placed.task i hi ((owner i hi) ▸ own)
  obtain ⟨ptr,num,read⟩ := layout.output_words m j hj (room j hj)
  rw [row] at ptr num read
  refine ⟨?_,?_,?_⟩
  · rw [ptr,num]; exact (room j hj).burstFit
  · rw [num]; exact placed.cap j hj
  · exact read.trans (congrArg (CompactFrame.pack w) payload)

/-- The full native machine witness for every owned row, in the final memory
written by the physical typed task batch. -/
theorem packedRows {w table count n d h : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (translate : Fragment IO) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n cells) (layout : Allocated w table count tasks)
    (room : ∀ j < count, (tasks j).cell.Room w) (control : ControlLayout pub m tasks count)
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (compiler : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ t, translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
        2*CompactPacket.allowance w d (cells i) t ≤ n^25) :
    CompactMachine.PackedRows (Frame.ofMemory pub m) (written m tasks count) (CompactPacket.driver translate d h) n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) := by
  have args := placed.arguments layout room control
  have owners := control.survives.2
  exact CompactPacket.packedRows translate cells hw (fun i hi own => (args i hi own).1)
    (fun i hi own => (args i hi own).2.1) (fun i hi own => (args i hi own).2.2)
    (fun i hi own => depth i hi ((owners i hi) ▸ own)) (fun i hi own => compiler i hi ((owners i hi) ▸ own))

/-- Complete chronological executions of this fixed preparation and dispatch table sum
to the product over the team's actual assigned cells. The private translator is used
only through true machine runs on the corresponding typed metadata. -/
theorem team_sum {w table count n d h : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (translate : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n cells)
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (depth : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ((cells i).directory.program (cells i).privateWires).FitsDepth d h)
    (compiler : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      ∃ t, translate.Runs t (io (Packet.bits (cells i).directory (cells i).privateWires) (cells i).external [])
        (io [] (cells i).external (serialized d ((cells i).directory.program (cells i).privateWires))) ∧
        2*CompactPacket.allowance w d (cells i) t ≤ n^25) :
    let gen := CompactPacket.driver translate d h
    let mac := CompactMachine.install gen n routines
    let f := Frame.ofMemory pub m
    ∃ pre t, Runs pub mac entry s m pre t (written m tasks count) ∧
      traceCost pre ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub (written m tasks count) (CompactMachine.choices gen n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro gen mac f
  let mt := written m tasks count
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owner⟩ := control.survives
  change Frame.ofMemory pub mt = f at ff
  change ∀ i < f.count, mt (f.address i) = m (f.address i) at owner
  have args := placed.arguments layout (fun i hi => (room i hi).2) control
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := by
      rw [ff]
      exact directory
    rw [← ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic = true)
      (by decide : entry.withoutAccept = true) prep (CompactMachine.mem_choices gen n routines)
      (by omega) endRoom (es := es) (bits := bits)
  · have hw : 0 < w := by cases w with
      | zero => simp at frame
      | succ w => exact Nat.zero_lt_succ w
    rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned = true) prep]
    rw [CompactPacket.sum_typed_directory pub translate cells hw (fun i hi own => (args i hi own).1)
      (fun i hi own => (args i hi own).2.1) (fun i hi own => (args i hi own).2.2)
      (fun i hi own => depth i hi ((owner i hi) ▸ own)) (fun i hi own => compiler i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owner i (by simpa using hi)]
    rw [same]

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBudget
section
/-! # Total burst charge of the physically prepared cell rows

Each owned call has one of the locally prepared pointers. Different calls occupy
different three-word rows, hence use different tasks. Summing the word lengths of
these actual calls is bounded by the sum of all lengths emitted by the local batch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CompactMachine

/-- The true directory charge reads every locally assigned packed argument at most once. -/
theorem PlacedRows.total_burst_le {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ((f.ownedRows mt 0 f.count).map (fun i => (mt (f.address i+2)).val)).sum ≤
      ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length := by
  classical
  intro f mt
  let rows := f.ownedRows mt 0 f.count
  have listed (i : ℕ) (hi : i ∈ rows) : i < f.count ∧ (m (f.address i)).val = f.team := by
    obtain ⟨h,own⟩ := List.mem_filter.mp hi
    have hlt : i < f.count := by simpa using h
    have owner : mt (f.address i) = m (f.address i) := control.survives.2 i hlt
    exact ⟨hlt,by simpa only [decide_eq_true_eq,owner] using own⟩
  have assigned (i : ℕ) (hi : i ∈ rows) := placed.task i (listed i hi).1 (listed i hi).2
  let pick (i : ℕ) := if hi : i ∈ rows then (assigned i hi).choose else 0
  have picked (i : ℕ) (hi : i ∈ rows) : pick i < count ∧ (tasks (pick i)).callRow = f.address i := by
    simp only [pick,dite_eq_left hi]
    exact ⟨(assigned i hi).choose_spec.1,(assigned i hi).choose_spec.2.1⟩
  have q (i : ℕ) (hi : i ∈ rows) :
      (mt (f.address i+2)).val = ((tasks (pick i)).cell.burst w).length := by
    obtain ⟨h,row⟩ := picked i hi
    rw [← row]
    exact (layout.output_words m _ h (room _ h)).2.1
  have nodup : rows.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have inj : Set.InjOn pick rows.toFinset := by
    intro i hi k hk eq
    have a := (picked i (List.mem_toFinset.mp hi)).2
    have b := (picked k (List.mem_toFinset.mp hk)).2
    rw [eq,b] at a
    simp [Frame.address] at a
    omega
  calc
    _ = ∑ i ∈ rows.toFinset, (mt (f.address i+2)).val := (List.sum_toFinset _ nodup).symm
    _ = ∑ i ∈ rows.toFinset, ((tasks (pick i)).cell.burst w).length :=
      Finset.sum_congr rfl (fun i hi => q i (List.mem_toFinset.mp hi))
    _ = ∑ j ∈ rows.toFinset.image pick, ((tasks j).cell.burst w).length := (Finset.sum_image (f := fun j => ((tasks j).cell.burst w).length) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (picked i (List.mem_toFinset.mp hi)).1)

/-- Every owned row in final memory retains the cap on its own physically constructed burst. -/
theorem PlacedRows.final_cap {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ i < f.count, (mt (f.address i)).val=f.team → (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
  intro f mt i hi own
  have owner := control.survives.2 i hi
  obtain ⟨j,hj,row,_⟩ := placed.task i hi (by simpa only [← owner] using own)
  rw [← row,(layout.output_words m j hj (room j hj)).2.1]
  exact placed.cap j hj

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedHistoryBounds
section
/-! # Resource bounds for every chronological prepared cell path

All branch choices are made inside a private clocked table. Each owned row probes
its own published length. Preparing the table adds only ordinary RAM instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CellMacro.Generator CompactMachine

private theorem choice_length {Q : Type*} {d : ℕ} {P : TeamPrivateTape.Table Q d}
    {n q t bs out u} (run : TeamPrivateFragment.Run P n q t bs out u) : bs.length ≤ n := by
  induction run with
  | stop => exact le_rfl
  | one _ _ ih => exact Nat.le_succ_of_le ih
  | two _ _ _ ih => exact Nat.succ_le_succ ih

private theorem scan_bounds {w n : ℕ} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (f : Frame) (m : Memory w) (cap : ∀ i < f.count, (m (f.address i)).val=f.team →
      (m (f.address i+2)).val ≤ TeamScales.width n (1/2)) (i : ℕ) (xs : List (Option Outcome))
    (span : i+xs.length ≤ f.count) (ad : f.Admitted m (install gen n routines) i xs) :
    ∀ e ∈ f.scanTrace m i xs, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
  induction xs generalizing i with
  | nil => simp [Frame.scanTrace,tick,TeamTranscript.Action.extra]
  | cons x xs ih =>
    obtain ⟨valid,rest⟩ := ad
    have hi : i < f.count := by simp at span; omega
    have tail := ih (i+1) (by simp at span; omega) rest
    have head : ∀ e ∈ f.rowTrace m i x, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      by_cases own : (m (f.address i)).val = f.team
      · rw [Frame.Valid,ite_eq_left own] at valid
        obtain ⟨o,rfl,_,ok⟩ := valid
        rw [install,Function.update_self] at ok
        obtain ⟨p,hp,_⟩ := (execute_iff_unique_path ..).mp ok
        have b : o.1.length ≤ n^25 := by
          rw [← hp.choices]
          exact (choice_length p.run).trans (time_le_of_lt_nativeClock hp.within)
        simp [Frame.rowTrace,tick,loadEvent,Frame.callEvent,Frame.burst,TeamTranscript.Action.extra,b]
        simpa using cap i hi own
      · have empty : x = none := by simpa [Frame.Valid,own] using valid
        subst x
        simp [Frame.rowTrace,tick,loadEvent,TeamTranscript.Action.extra]
    exact fun e he => (List.mem_append.mp he).elim (head e) (tail e)

/-- The full three-word row scan respects the paper's private clock and per-burst cap.
Its charged ticks depend on the true emitted lengths of this team's tasks. -/
theorem directory_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ f.histories pub mt (choices gen n),
      TeamContraction.Within (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length) (TeamScales.width n (1/2)) (n^25) es := by
  classical
  intro f mt es he
  obtain ⟨xs,hx,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  have costs := f.directory_charge pub mt (install gen n routines) xs ad
  have all : ∀ e ∈ setupTrace pub mt ++ f.scanTrace mt 0 xs,
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have start : ∀ e ∈ setupTrace pub mt,
        e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
      simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
    have scan := scan_bounds gen routines f mt (placed.final_cap layout room control) 0 xs (by omega) ad
    exact fun e he => (List.mem_append.mp he).elim (start e) (scan e)
  refine ⟨?_,fun e he => (all e he).1,fun e he => (all e he).2⟩
  change traceCost _ ≤ _
  rw [costs,len]
  exact Nat.add_le_add_left (placed.total_burst_le layout room control) _

/-- Combining the deterministic typed preparation with every accepted cell history
adds precisely its ordinary-prefix cost to the directory tick allowance. -/
theorem prepared_within {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (gen : Fragment IO) (routines : TeamOpcode.Macros w 8)
    (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) {s t : Bank w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub (install gen n routines) entry s m pre t (written m tasks count)) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ es ∈ CompactBatch.preparedHistories pre f pub mt (choices gen n),
      TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es := by
  intro f mt es he
  obtain ⟨tail,ht,rfl⟩ := Finset.mem_map.mp he
  have bounded := directory_within gen routines placed layout room control tail ht
  have prefixBound (e : TeamRAM.Event w) (he : e ∈ pre) :
      e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have p := prep.deterministic_extra (by decide) e he
    have bits := (prep.unsigned_events (by decide) e he).1
    rw [bits]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++tail)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (prefixBound e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add_left bounded.cost _

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalPrepare
section
/-! # The consecutive supplemental and typed argument scans in the signed cell evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellSparse CellSparse.Packet

/-- The physical placement and measured private records of one owned generator cell. -/
structure Owned (Site : Type) where
  /-- Actual sparse packet with original boxes, ordinary rows, reports and external wires. -/
  placed : Placed Site
  /-- The four supplemental controls and the reserved tail position. -/
  layout : Layout
  /-- Beginning of the ordinary geometry record array. -/
  geometry : ℕ
  /-- Supplemental records emitted from private original site descriptions. -/
  extra : List Record
  /-- Owner column of the subsequent call row. -/
  callRow : ℕ

/-- The quantities compared with the actual runtime sidecar counters. -/
def Owned.cell {Site : Type} (o : Owned Site) : Cell :=
  ⟨o.layout,measured o.geometry o.placed.rows o.extra⟩

/-- Actual typed argument of this cell, with four tail descriptors in the order
emitted by the supplemental prepass. -/
def Owned.typed {Site : Type} (o : Owned Site) : TypedBatch.Task :=
  ⟨Supplement.task o.layout o.placed o.geometry o.extra,o.callRow⟩

variable {Site : Type} {w tasks controls count : ℕ}

/-- Physical data from the task and control table producers, public geometry, private
sidecar scan and boundary delivery. The record count of the public geometry is read
from the first word of its existing array. -/
structure Initial (o : Owned Site) (tasks controls i : ℕ) (m : Memory w) : Prop where
  taskRow : o.typed.Stored m tasks i
  controlRow : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  tailBase : readings m (o.layout.tail+1) = o.geometry
  tailLength : readings m (o.layout.tail+2) = 1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  privateCount : readings m o.layout.counters = o.extra.length
  privateWords : readings m (o.layout.counters+1) = (o.extra.flatMap record).length
  report : o.layout.reportWords = (fieldList vector o.placed.reports).length
  prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail
  original : Original o.placed o.layout o.geometry o.extra m
  mergeRoom : Room o.cell w
  typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w
  separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged

/-- Decode all ten initial supplemental reads from the two actual table rows and
the original producer arrays. The exclusive descriptor endpoint follows from the
seven-word row and the known number of trailing descriptors. -/
theorem Initial.stored {m : Memory w} {o : Owned Site} {i : ℕ} (h : Initial o tasks controls i m) :
    Stored o.cell tasks controls i m := by
  have geom := h.original.geom ⟨0,by simp [fieldList]⟩
  refine ⟨tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra h.prefixEnd h.taskRow,
    h.controlRow ⟨0,by simp⟩,h.controlRow ⟨1,by simp⟩,h.controlRow ⟨2,by simp⟩,
    h.controlRow ⟨3,by simp⟩,h.tailBase,h.tailLength,?_,h.privateCount,h.privateWords⟩
  simpa [fieldList,Owned.cell,measured] using geom

/-- Address protection for the two successive scans. The physical task and scalar
frame words must survive the supplemental descriptor patches. The typed batch then
uses its own chronological source and output separation. -/
structure Allocation (frame tasks controls count w : ℕ) (owned : ℕ → Owned Site) : Prop where
  scanReads : ∀ j < count, ∀ k < j, ∀ a ∈ (owned j).cell.sources tasks controls j, (owned k).cell.Outside a
  originals : ∀ i < count, ∀ k ≤ i, ∀ a, originalSource (owned i).placed (owned i).layout
    (owned i).geometry (owned i).extra a → (owned k).cell.Outside a
  patched : ∀ i < count, ∀ k, i < k → k < count → ∀ a,
    (owned i).typed.SourceAt tasks i a → (owned k).cell.Outside a
  taskRows : ∀ i < count, ∀ k < count, ∀ j < 7, (owned k).cell.Outside (tasks+7*i+j)
  frameWords : ∀ k < count, ∀ j ∈ [30,89,90], (owned k).cell.Outside (frame+j)
  typed : TypedBatch.Allocated w tasks count (fun i => (owned i).typed)

/-- The two consecutive native entries used by the real signed evaluator. -/
def prepareArguments : Code := .seq entry TypedBatch.entry

set_option maxRecDepth 3500 in
/-- First patch only the owned cells using their private counts, then run the real
typed initializer on all patched chunks and publish both argument fields in each call
row. Both stages share one memory and the ordinary evaluator frame. -/
theorem prepareArguments_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30) = w) (len : readings m ((pub 0).val+90) = count)
    (base : readings m ((pub 0).val+89) = tasks) (ctrl : readings m (readings m ((pub 0).val+92)+11) = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) tasks controls i m)
    (alloc : Allocation (pub 0).val tasks controls count w owned) :
    let cells := fun i => (owned i).cell
    let rows := fun i => (owned i).typed
    let patched := written m cells count
    ∃ es t, Runs pub mac prepareArguments s m es t (TypedBatch.written patched rows count) ∧
      traceCost es ≤ 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
        (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (rows k).cell.cost w) j)+1 ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ TypedBatch.Ready tasks count count t := by
  intro cells rows patched
  obtain ⟨xs,u,merge,b₁,_,_⟩ := entry_run (pub := pub) (mac := mac) s m cells frame pointer len base ctrl
    taskFit controlFit (fun i hi => ⟨(init i hi).stored,(init i hi).mergeRoom⟩) alloc.scanReads
  have kept (j : ℕ) (hj : j ∈ [30,89,90]) : patched ((pub 0).val+j) = m ((pub 0).val+j) :=
    preserve m cells (i := 0) (Nat.zero_le _) _ (fun k _ hk => alloc.frameWords k hk j hj)
  have source (i : ℕ) (hi : i < count) : (rows i).Stored patched tasks i ∧ (rows i).cell.Stored patched := by
    have h := init i hi
    exact ⟨task_row m cells _ h.taskRow (alloc.taskRows i hi),
      typed_stored m cells hi (owned i).placed (owned i).geometry (owned i).callRow (owned i).extra rfl
        h.report h.prefixEnd h.stored h.mergeRoom h.original h.separateCount (alloc.originals i hi) (alloc.patched i hi)⟩
  obtain ⟨ys,t,initRun,b₂,done⟩ := TypedBatch.entry_run pub mac u patched rows (by omega)
    ((congrArg Fin.val (kept 30 (by decide))).trans width) ((congrArg Fin.val (kept 89 (by decide))).trans base)
    ((congrArg Fin.val (kept 90 (by decide))).trans len) taskFit alloc.typed source (fun i hi => (init i hi).typedRoom)
  have full := merge.seq initRun
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
section
/-! # Original chunk sources on the memory between the supplemental and exterior passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellSparse CellSparse.Packet

variable {w count tasks controls : ℕ} {Site : Type}

/-- The source placement restricted to the packet metadata read by the supplemental pass. -/
def Owned.metadata (o : Owned Site) : Placed Site := { o.placed with external := [] }

/-- The original descriptor prefix, original-site bodies, geometry and supplemental
records supply all the metadata reads before an exterior buffer is encoded. -/
theorem metadataOriginal (o : Owned Site) (m : Memory w)
    (rows : WordsAt (readings m) o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed)))
    (boxes : ∀ c ∈ prefixChunks o.placed, c.Stored (readings m))
    (geom : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports))
    (supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record)) :
    Original o.metadata o.layout o.geometry o.extra m := by
  refine ⟨rows,boxes,geom,supp,?_⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero j hj)

/-- The real seven-word row survives the supplemental stores. Its full patched
descriptor stream and original-site sources are readable before the sparse pass
publishes the encoded exterior and its two replacement operands. -/
theorem patchedMetadata (m : Memory w) (owned : ℕ → Owned Site) (i : ℕ) (hi : i<count) :
    let o := owned i
    let cells := fun j => (owned j).cell
    let patched := written m cells count
    o.typed.Stored m tasks i →
    Stored o.cell tasks controls i m → Room o.cell w →
    o.layout.reportWords=(fieldList vector o.placed.reports).length →
    o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail →
    Original o.metadata o.layout o.geometry o.extra m →
    (o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged) →
    (∀ k ≤ i, ∀ a, originalSource o.metadata o.layout o.geometry o.extra a → (cells k).Outside a) →
    (∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task o.layout o.metadata o.geometry o.extra,o.callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
      (cells k).Outside a) →
    (∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) →
    o.typed.Stored patched tasks i ∧
      WordsAt (readings patched) o.typed.cell.descriptorBase (CellPacket.descriptors o.typed.cell.chunks) ∧
      ∀ c ∈ o.typed.cell.chunks, c.Stored (readings patched) := by
  intro o cells patched row scalars room report prefixEnd original self early later taskRows
  have source := typed_stored m cells hi o.metadata o.geometry o.callRow o.extra rfl report prefixEnd
    scalars room original self early later
  exact ⟨task_row m cells o.typed row taskRows,source.descriptors,source.chunks⟩

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeSource
section
/-! # The source sections used before exterior compression

The supplemental writer reads the original counts and patches four chunk
descriptors. Its successor reads the chunk sources together with the true
occupied exterior spans. The possibly vacant logical exterior lanes need
no physical content for the descriptor and chunk readback proved here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch

/-- View of the original placement restricted to the geometric and private
chunk sections, before the exterior writer publishes its separate encoding. -/
def chunkPlacement {Site : Type} (p : Placed Site) : Placed Site := {p with external := []}

/-- The actual seven-word task, four control words, geometry section and
returned sidecar counts give every scalar read by the supplemental writer. -/
theorem merge_stored {Site : Type} {w table controls i : ℕ} (o : Owned Site) (m : Memory w)
    (task : o.typed.Stored m table i)
    (control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (tailBase : readings m (o.layout.tail+1)=o.geometry)
    (tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords)
    (privateCount : readings m o.layout.counters=o.extra.length)
    (privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length)
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail)
    (geometry : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports)) :
    Stored o.cell table controls i m := by
  have h := geometry ⟨0,by simp [fieldList]⟩
  refine ⟨tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix task,
    control ⟨0,by simp⟩,control ⟨1,by simp⟩,control ⟨2,by simp⟩,control ⟨3,by simp⟩,
    tailBase,tailLength,?_,privateCount,privateWords⟩
  simpa [fieldList,Owned.cell,measured] using h

/-- Original scalar and section words at one actual owned supplemental row. -/
structure MergeFields {w : ℕ} {Site : Type} (o : Owned Site) (table controls i : ℕ) (m : Memory w) : Prop where
  /-- The original seven-word task header as published by the owner scan. -/
  task : o.typed.Stored m table i
  /-- Four indirect controls of this same original row. -/
  control : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  /-- Base of the original record and report geometry. -/
  tailBase : readings m (o.layout.tail+1)=o.geometry
  /-- Length of the original unmerged geometric tail section. -/
  tailLength : readings m (o.layout.tail+2)=1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  /-- Sidecar scanner's actual record count. -/
  privateCount : readings m o.layout.counters=o.extra.length
  /-- Sidecar scanner's actual scalar-word count. -/
  privateWords : readings m (o.layout.counters+1)=(o.extra.flatMap record).length
  /-- The control's report word count comes from its geometric report fields. -/
  reports : o.layout.reportWords=(fieldList vector o.placed.reports).length
  /-- The first supplemental descriptor follows the original opaque chunks. -/
  prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail
  /-- All four original chunk-source sections, including the real private boxes. -/
  original : Original (chunkPlacement o.placed) o.layout o.geometry o.extra m
  /-- Scalar arithmetic of the fixed merge row fits. -/
  room : Room o.cell w
  /-- This cell's merged count lives outside its four rewritten descriptors. -/
  separate : o.layout.merged<o.layout.tail ∨ o.layout.tail+12≤o.layout.merged

/-- Chronological separation of the actual original and patched sections and
the seven-word task table. Only descriptor and chunk addresses occur. -/
structure MergeRanges {Site : Type} (owned : ℕ → Owned Site) (count table controls : ℕ) : Prop where
  /-- The ten scalar operands of each later merge row survive earlier patches. -/
  scanReads : ∀ i < count, ∀ j < i, ∀ a ∈ (owned i).cell.sources table controls i, (owned j).cell.Outside a
  /-- The original chunks stay readable through their own merge iteration. -/
  originals : ∀ i < count, ∀ k ≤ i, ∀ a, originalSource (chunkPlacement (owned i).placed)
    (owned i).layout (owned i).geometry (owned i).extra a → (owned k).cell.Outside a
  /-- Once the four descriptors are patched, later rows leave the initializer's
  descriptors and actual chunks intact. -/
  patched : ∀ i < count, ∀ k, i<k → k<count → ∀ a,
    (⟨Supplement.task (owned i).layout (chunkPlacement (owned i).placed) (owned i).geometry (owned i).extra,
      (owned i).callRow⟩ : TypedBatch.Task).SourceAt table i a → (owned k).cell.Outside a
  /-- Every seven-word task header survives the whole merge. -/
  taskRows : ∀ i < count, ∀ k < count, ∀ j < 7, (owned k).cell.Outside (table+7*i+j)

/-- Decode every original scalar from the physical merge source. -/
theorem MergeFields.scalar {w table controls i : ℕ} {Site : Type} {o : Owned Site} {m : Memory w}
    (h : MergeFields o table controls i m) : Stored o.cell table controls i m :=
  merge_stored o m h.task h.control h.tailBase h.tailLength h.privateCount h.privateWords h.prefixEnd h.original.geom

/-- Actual geometric and original opaque sources at the next sparse writer's
typed row after all the supplemental patches. -/
theorem MergeRanges.sources {w table controls count : ℕ} {Site : Type} {owned : ℕ → Owned Site}
    (ranges : MergeRanges owned count table controls) (m : Memory w)
    (fields : ∀ i < count, MergeFields (owned i) table controls i m) (i : ℕ) (hi : i<count) :
    let t := (owned i).typed
    let mt := written m (fun j => (owned j).cell) count
    t.Stored mt table i ∧ WordsAt (readings mt) t.cell.descriptorBase (CellPacket.descriptors t.cell.chunks) ∧
      ∀ c ∈ t.cell.chunks, c.Stored (readings mt) := by
  let h := fields i hi
  exact patchedMetadata m owned i hi h.task h.scalar h.room h.reports h.prefixEnd h.original h.separate
    (ranges.originals i hi) (ranges.patched i hi) (ranges.taskRows i hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetRowCost
section
/-! # The physical charge of one reported subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure
open private rectangle from OAI.Fused.B0292x1

variable {A : Type} {ea : A → List Bool} {dir : A → Directory} {label : A → ℕ} {bits : A → List ℕ}

/-- Total size of the fixed generator templates used to allocate and consume one
local prefix-count rectangle. -/
def scopedGlue : ℕ := layoutSize (.lit 0) + (serialized 8 (.fixed .guess)).length +
  (serialized 8 (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))).length+1

private theorem scoped_nat {a b c d e f g h m n u w : ℕ}
    (ha : a ≤ 10^19*(m+w+1)) (hb : b ≤ 3*(u+w+1)) (hc : c ≤ 3*(u+w+1))
    (hd : d ≤ 10^20*(a+b+1)) (he : e ≤ 10^20*(a+c+1))
    (hf : f ≤ 10^12*(n+e)) (hg : g ≤ 10^12*(d+f)) (hh : h = g) :
    h ≤ 10^70*(m+n+u+w+1) := by omega

/-- Scoping local flags has affine overhead in the actual scalar and statement
calls. Both fixed loop bodies are printed once, regardless of flag count. -/
theorem meter_scopedFlags {n : A → ℕ} {s : A → Stmt} (hn : Procedure ea Nat.bits n)
    (hs : Statement ea s) (x : A) :
    (scopedFlags hn hs).meter x ≤ 10^70*(hn.meter x+hs.meter x+(ea x).length+scopedGlue+1) := by
  let bound := litAddr hn
  let begin := constStmt ea (.fixed .guess)
  let finish := constStmt ea (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))
  let firstLoop := loopStmt bound begin
  let finalLoop := loopStmt bound finish
  let rest := seqStmt hs finalLoop
  apply scoped_nat (a := addrMeter bound x) (b := begin.meter x) (c := finish.meter x)
    (d := firstLoop.meter x) (e := finalLoop.meter x) (f := rest.meter x) (g := (seqStmt firstLoop rest).meter x)
  · apply (meter_litAddr hn x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · apply (meter_constStmt ea _ x).trans
    apply Nat.mul_le_mul_left
    unfold scopedGlue; omega
  · exact meter_loopStmt ..
  · exact meter_loopStmt ..
  · exact meter_seqStmt ..
  · exact meter_seqStmt ..
  · rfl

/-- All genuine child invocations of a reported row, measured on their actual
words. The count and rectangular-scratch routines are charged on one binary
number. The factor sweep and terminal printer each use their own localized input. -/
noncomputable def rowCharge (D : Directory) (i : ℕ) (bs : List ℕ) : ℕ :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  getVisitCount.meter D + gadgetRectangle.meter cap + gadgetInit.meter cap +
  (Local.sweepPrinter .gadget).meter ((cap,aux,i),D) + Finish.printer.meter (0,aux,cap,bs)

private theorem row_nat {G R I S F A B C N W Z V K P T Q U Y H : ℕ}
    (hA : A ≤ 6*(N+G)) (hB : B ≤ 6*(A+R)) (hC : C ≤ 3*(Z+1))
    (hP : P ≤ 2*10^9*(B+V)) (hT : T ≤ 2*10^9*(A+P))
    (hQ : Q ≤ 2*10^9*(T+N)) (hU : U ≤ 6*(Q+S))
    (hY : Y ≤ 10^32*(C+B+A+K+F)) (hH : H ≤ 6*(A+I)) :
    10^70*(B+10^12*(H+10^12*(U+Y))+Z+W+1) ≤
      10^140*(N+V+K+Z+W+(G+R+I+S+F)+1) := by omega

/-- The actual full row printer has affine overhead in its genuine local
subcalls, with no polynomial evaluated on the ambient directory by the
constant-size scalar or local finish printers. -/
theorem gadgetRow_meter_le (hd : Procedure ea Typed.directory dir) (hi : Procedure ea Nat.bits label)
    (hs : Procedure ea Typed.naturals bits) (x : A) :
    (gadgetRowStmt hd hi hs).meter x ≤ 10^140*(hd.meter x+hi.meter x+hs.meter x+
      (ea x).length+scopedGlue+rowCharge (dir x) (label x) (bits x)+1) := by
  let D := dir x
  let c := D.visitCount
  let a := (c+1)*(c+1)
  let i := label x
  let bs := bits x
  let cp := getVisitCount.comp hd
  let ax := rectangle cp
  let zero := constant ea Nat.bits 0
  let ai := ax.pair hi
  let ps := cp.pair ai
  let args := ps.pair hd
  let sweep := Local.sweepStmt .gadget hd ps
  let term := Finish.localStmt zero ax cp hs
  let init := gadgetInit.comp cp
  let tail := seqStmt sweep term
  let check := seqStmt init tail
  have h₁ : cp.meter x ≤ 6*(hd.meter x+getVisitCount.meter D) := meter_comp ..
  have h₂ : ax.meter x ≤ 6*(cp.meter x+gadgetRectangle.meter c) := meter_comp ..
  have hz : zero.meter x ≤ 3*((ea x).length+1) := by
    simpa only [show (0 : ℕ).bits = [] by rfl,List.length_nil,Nat.add_zero] using meter_constant ea Nat.bits 0 x
  have hf : term.meter x ≤ 10^32*(zero.meter x+ax.meter x+cp.meter x+hs.meter x+
    Finish.printer.meter (0,a,c,bs)) := Finish.local_meter ..
  have hi' : init.meter x ≤ 6*(cp.meter x+gadgetInit.meter c) := meter_comp ..
  have hs' : sweep.meter x ≤ 6*(args.meter x+(Local.sweepPrinter .gadget).meter ((c,a,i),D)) :=
    meter_comp ..
  have htail := meter_seqStmt sweep term x
  have hcheck := meter_seqStmt init tail x
  have hscope := meter_scopedFlags ax check x
  apply hscope.trans
  have htail' : tail.meter x ≤ _ := htail
  have hcheck' : check.meter x ≤ 10^12*(init.meter x+10^12*(sweep.meter x+term.meter x)) :=
    hcheck.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left htail' _))
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left hcheck' _) _) _) _)).trans
  exact row_nat h₁ h₂ hz (meter_pair ax hi x) (meter_pair cp ai x) (meter_pair ps hd x) hs' hf hi'

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportRowSource
section
/-! # Physical fields for one original indexed gadget subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The stored bit vector of an actual subtotal and its ordinal already fit in
the complete typed directory. -/
theorem report_argument_length (D : Directory) (i : Fin D.reportedCounts.length) :
    (prodCode Typed.directory (prodCode Nat.bits Typed.naturals) (D,i.val,D.reportedCounts[i])).length+1 ≤
      6*((Typed.directory D).length+1) := by
  let reports := listCode Typed.naturals D.reportedCounts
  have hi : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self
  have hn := list_length_le_code Typed.naturals D.reportedCounts
  have hb := code_le_of_mem Typed.naturals (List.getElem_mem (l := D.reportedCounts) i.isLt)
  have hh : reports.length ≤ (Typed.directory D).length := by
    simp only [reports,Typed.directory,prodCode,pairBits_length]
    omega
  change (Typed.naturals D.reportedCounts[i]).length ≤ reports.length at hb
  change _ ≤ reports.length at hn
  have ht := i.isLt
  simp only [prodCode,pairBits_length]
  omega

/-- Specialize the complete row printer to the directory, binary index, and
named wire list supplied by the native indexed report traversal. -/
theorem reportRow_meter_components (D : Directory) (i : Fin D.reportedCounts.length) :
    reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ 10^149*((Typed.directory D).length+
      scopedGlue+rowCharge D i D.reportedCounts[i]+1) := by
  let enc := prodCode Nat.bits Typed.naturals
  let x := (D,i.val,D.reportedCounts[i])
  let env := first Typed.directory enc
  let rest := second Typed.directory enc
  let hd := (identity Typed.directory).comp env
  let hi := (first Nat.bits Typed.naturals).comp rest
  let hs := (second Nat.bits Typed.naturals).comp rest
  have hx := report_argument_length D i
  have he := meter_first Typed.directory enc x
  have hr := meter_second Typed.directory enc x
  have hdir := meter_comp (identity Typed.directory) env x
  have hid := meter_identity Typed.directory D
  have hidx := meter_comp (first Nat.bits Typed.naturals) rest x
  have hlist := meter_comp (second Nat.bits Typed.naturals) rest x
  have hf := meter_first Nat.bits Typed.naturals x.2
  have hsnd := meter_second Nat.bits Typed.naturals x.2
  have hpair : (enc x.2).length ≤ (prodCode Typed.directory enc x).length := by
    rw [prodCode,pairBits_length]; omega
  change env.meter x ≤ _ at he
  change rest.meter x ≤ _ at hr
  change hd.meter x ≤ 6*(env.meter x+(identity Typed.directory).meter D) at hdir
  change hi.meter x ≤ 6*(rest.meter x+(first Nat.bits Typed.naturals).meter x.2) at hidx
  change hs.meter x ≤ 6*(rest.meter x+(second Nat.bits Typed.naturals).meter x.2) at hlist
  change (prodCode Typed.directory enc x).length+1 ≤ _ at hx
  change (first Nat.bits Typed.naturals).meter x.2 ≤ 10*((enc x.2).length+1) at hf
  change (second Nat.bits Typed.naturals).meter x.2 ≤ 300*((enc x.2).length+1) at hsnd
  apply (gadgetRow_meter_le hd hi hs x).trans
  change 10^140*(hd.meter x+hi.meter x+hs.meter x+(prodCode Typed.directory enc x).length+scopedGlue+
    rowCharge D i D.reportedCounts[i]+1) ≤ _
  omega

/-- A bound on raw fields gives a polynomial bound on every scalar entering
the local report printer and its factor sweep. -/
theorem report_params_bound (D : Directory) (i : Fin D.reportedCounts.length) {p U B j n : ℕ}
    (hraw : RawFields D p U) (hU : U ≤ B*(n+2)^j) :
    Local.ParamsBound (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val)
      ((B+2)^6*(n+2)^(6*j)) ∧ U ≤ (B+2)^6*(n+2)^(6*j) := by
  let Z := (n+2)^j
  have hZ : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have hbase : U+2 ≤ (B+2)*Z := by rw [Nat.add_mul]; change U ≤ B*Z at hU; omega
  have htop : (U+2)^6 ≤ (B+2)^6*(n+2)^(6*j) := by
    simpa only [Nat.mul_pow,Z,← Nat.pow_mul,Nat.mul_comm j 6] using Nat.pow_le_pow_left hbase 6
  have hvc := resolved_prefix_le D hraw D.blocks.length
  simp only [List.take_length] at hvc
  change D.visitCount ≤ U^3 at hvc
  have hplus : D.visitCount+1 ≤ (U+2)^3 := by
    apply (Nat.add_le_add_right hvc 1).trans
    nlinarith only [Nat.zero_le (U^2),Nat.zero_le U]
  have haux := Nat.pow_le_pow_left hplus 2
  rw [← pow_mul] at haux
  have hval : U ≤ (U+2)^6 := (show U ≤ U+2 by omega).trans (Nat.le_self_pow (by decide) _)
  have hv : D.visitCount ≤ (U+2)^6 := (Nat.le_succ _).trans (hplus.trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have hi : i.val ≤ U := i.isLt.le.trans hraw.lengths.2.2
  exact ⟨⟨hv.trans htop,(by simpa only [pow_two] using haux.trans htop),hi.trans (hval.trans htop)⟩,
    hval.trans htop⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportRowWidths
section
/-! # Binary sizes of the local procedures used by one indexed subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

/-- The prefix cap, its scratch rectangle and the binary gadget index have
at most a constant times the largest raw field's bit length. -/
theorem report_params_width (D : Directory) (i : Fin D.reportedCounts.length) {p U : ℕ}
    (raw : RawFields D p U) :
    Local.ParamsWidth (D.visitCount,(D.visitCount+1)*(D.visitCount+1),i.val) (17*(U.size+1)) := by
  obtain ⟨h,_⟩ := report_params_bound D i (B := 1) (j := 1) (n := U) raw (by simp)
  have small (x : ℕ) (hx : x ≤ 3^6*(U+2)^6) : x.size+1 ≤ 17*(U.size+1) := by
    have h := size_of_polynomial_field hx
    rw [show (3^6 : ℕ).size = 10 by decide] at h
    omega
  exact ⟨small _ h.1,small _ h.2.1,small _ h.2.2⟩

private theorem scalar_meter {T : Type} {enc : T → List Bool} {f : ℕ → T} (p : Procedure Nat.bits enc f) :
    ∃ C d : ℕ, ∀ n, p.meter n ≤ C*(n.size+1)^d := by
  let d := p.bound.natDegree+1
  obtain ⟨C,h⟩ := Measured.of_degree Nat.size d (Nat.succ_pos _) p id
    (Nat.le_succ _) (H := 1) (by intro n; simp [Nat.size_eq_bits_len])
  exact ⟨C,d,h⟩

/-- After the true visit count is computed, the scalar initialization and
rectangle computation each run on its canonical binary encoding. -/
theorem scalarRow_polylog (B j : ℕ) : ∃ C k : ℕ, ∀ cap L : ℕ, 0 < L →
    cap.size+1 ≤ B*L^j → gadgetRectangle.meter cap + gadgetInit.meter cap ≤ C*L^k := by
  obtain ⟨P,d,hp⟩ := scalar_meter gadgetRectangle
  obtain ⟨Q,e,hq⟩ := scalar_meter gadgetInit
  refine ⟨P*B^d+Q*B^e,j*(d+e),fun cap L hL hc => ?_⟩
  have grow (a i : ℕ) (h : a ≤ i) : L^(j*a) ≤ L^(j*i) :=
    Nat.pow_le_pow_right hL (Nat.mul_le_mul_left _ h)
  have h₁ := (hp cap).trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hc d))
  have h₂ := (hq cap).trans (Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hc e))
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc] at h₁ h₂
  rw [Nat.add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (grow d (d+e) (by omega))))
    (h₂.trans (Nat.mul_le_mul_left _ (grow e (d+e) (by omega))))

/-- The localized terminal printer is polynomial in the global logarithmic
width, for every original report whose address count has that scale. -/
theorem terminalRow_polylog (B j R k : ℕ) : ∃ C e : ℕ, ∀ (D : Directory) (p U L : ℕ)
    (i : Fin D.reportedCounts.length), 0 < L → RawFields D p U → U.size+1 ≤ B*L^j →
    D.reportedCounts[i].length ≤ R*L^k →
    Finish.printer.meter (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) ≤ C*L^e := by
  obtain ⟨C,e,h⟩ := Finish.printer_polylog (17*B+R+1) (j+k)
  refine ⟨C,e,fun D p U L i hL raw hu hr => ?_⟩
  have plus : L-1+1 = L := by omega
  have hj := Nat.pow_le_pow_right hL (Nat.le_add_right j k)
  have hk := Nat.pow_le_pow_right hL (Nat.le_add_left k j)
  have hwidth := report_params_width D i raw
  have hnum : 17*(U.size+1) ≤ (17*B+R+1)*L^(j+k) := by
    calc _ ≤ 17*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = 17*B*L^j := (Nat.mul_assoc ..).symm
         _ ≤ _ := Nat.mul_le_mul (by omega) hj
  have he := h (0,(D.visitCount+1)*(D.visitCount+1),D.visitCount,D.reportedCounts[i]) (L-1)
  rw [plus] at he
  apply he
  · exact hr.trans (Nat.mul_le_mul (by omega) hk)
  · exact Nat.zero_le _
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.2.1.trans hnum)
  · rw [Nat.size_eq_bits_len]; exact (Nat.le_succ _).trans (hwidth.1.trans hnum)
  · intro a ha
    have hu' := Nat.size_le_size ((raw.reports _ (List.getElem_mem i.isLt)).2 _ ha)
    rw [Nat.size_eq_bits_len]
    exact hu'.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalBlockCost
section
/-! # Sharp native cost of printing one prepared private box

The box is traversed once in factor order. Only the one-copy bodies are printed under
the loop header. At each ordinal the call sends the prepared scalar header and that
factor's own table to the local printer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (serialized)

private abbrev ctxCode := prodCode paramsCode fieldsCode
private abbrev tailCode := prodCode Nat.bits (listCode Typed.factor)

private noncomputable abbrev copiesP :=
  (Procedure.first Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private noncomputable abbrev factorsP :=
  (Procedure.second Nat.bits (listCode Typed.factor)).comp (Procedure.second ctxCode tailCode)

private theorem fields_read (x : BlockData) : copiesP.meter x ≤ 4000*((blockDataCode x).length+1) ∧
    factorsP.meter x ≤ 4000*((blockDataCode x).length+1) := by
  have h := Procedure.meter_second ctxCode tailCode x
  have c := Procedure.meter_first Nat.bits (listCode Typed.factor) x.2
  have f := Procedure.meter_second Nat.bits (listCode Typed.factor) x.2
  have hc := Procedure.meter_comp (Procedure.first Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  have hf := Procedure.meter_comp (Procedure.second Nat.bits (listCode Typed.factor)) (Procedure.second ctxCode tailCode) x
  change copiesP.meter x ≤ 6*(_+(Procedure.first Nat.bits (listCode Typed.factor)).meter x.2) at hc
  change factorsP.meter x ≤ 6*(_+(Procedure.second Nat.bits (listCode Typed.factor)).meter x.2) at hf
  change _ ≤ 300*((blockDataCode x).length+1) at h
  have hw : (tailCode x.2).length ≤ (blockDataCode x).length := by
    simp only [blockDataCode,tailCode,prodCode,pairBits_length]; omega
  change _ ≤ 10*((tailCode x.2).length+1) at c
  change _ ≤ 300*((tailCode x.2).length+1) at f
  omega

set_option maxHeartbeats 2400000 in
/-- A prepared block costs one indexed traversal of its one-copy factor list.
The separate input-sensitive local printer bound is required only for the factors
actually present at their real ordinals. -/
theorem blockPrinter_meter (mode : Pass) : ∃ K : ℕ, ∀ (x : BlockData) (P : ℕ),
    (∀ i : Fin x.2.2.length, (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt)) ≤ P) →
    (blockPrinter mode).meter x ≤ K*(x.2.2.length+1)*((blockDataCode x).length+1)^9*(P+1)^2 := by
  obtain ⟨I,item⟩ := itemPacket_measured
  obtain ⟨M,seqBound⟩ := meter_sequenceMapIdx blockDataCode Typed.factor (Factor.truth [] [])
  let row := (printer mode).comp itemPacket
  let tree := fun (b : BlockData) (j : ℕ) (f : Factor) => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)
  let cmds := sequenceMapIdx (f:=tree) (.truth [] []) factorsP row
  let overhead := 48*I+4^9+4043
  let hdr := 10^19*(4001+layoutSize (.lit 0))
  refine ⟨10^20*(hdr+M*overhead+1),?_⟩
  intro x P hP
  let S := (blockDataCode x).length+1
  let N := x.2.2.length
  let D := S^9*(P+1)^2
  let Z := (N+1)*D
  let R := prodCode blockDataCode (listCode Typed.factor)
  have hs : 0 < S := Nat.zero_lt_succ _
  have hlist : (listCode Typed.factor x.2.2).length+1 ≤ S := by
    simp only [S,blockDataCode,prodCode,pairBits_length]; omega
  have hn : N+1 ≤ S := by have := list_length_le_code Typed.factor x.2.2; dsimp [N]; omega
  have hraw : (R (x,x.2.2)).length+1 ≤ 4*S := by
    change (pairBits (blockDataCode x) (listCode Typed.factor x.2.2)).length+1 ≤ _
    rw [pairBits_length]
    dsimp only [S] at hlist ⊢; omega
  have hw (i : Fin x.2.2.length) :
      (prodCode blockDataCode (prodCode Nat.bits Typed.factor) (x,i.val,(x.2.2[i.val]'i.isLt))).length+1 ≤ 8*S := by
    have hb : i.val.bits.length ≤ i.val := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := code_le_of_mem Typed.factor (List.getElem_mem (l:=x.2.2) i.isLt)
    have hi := i.isLt
    change (pairBits (blockDataCode x) (pairBits i.val.bits (Typed.factor (x.2.2[i.val]'i.isLt)))).length+1 ≤ _
    rw [pairBits_length,pairBits_length]
    dsimp only [S] at hn hlist ⊢; omega
  let C := 6*(8*I*S+P)
  have rcost (i : Fin x.2.2.length) : row.cost (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ C := by
    have it := (item (x,i.val,(x.2.2[i.val]'i.isLt))).trans (by
      simpa only [pow_one] using Nat.mul_le_mul_left I (hw i))
    have hp := hP i
    have hm := Procedure.meter_comp (printer mode) itemPacket (x,i.val,(x.2.2[i.val]'i.isLt))
    change row.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ 6*(itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt))+
      (printer mode).meter (x.1,i.val,(x.2.2[i.val]'i.isLt))) at hm
    change itemPacket.meter (x,i.val,(x.2.2[i.val]'i.isLt)) ≤ I*(8*S) at it
    apply (Procedure.cost_le_meter ..).trans hm |>.trans
    rw [show C=6*(I*(8*S)+P) by dsimp [C]; ring]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add it hp)
  have rout (i : Fin x.2.2.length) : (serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length ≤ P := by
    have h := Procedure.words_le_meter (printer mode) (x.1,i.val,(x.2.2[i.val]'i.isLt))
    change _+(serialized 8 (tree x i (x.2.2[i.val]'i.isLt))).length+1 ≤ _ at h
    have := hP i
    omega
  have seq := seqBound (f:=tree) factorsP row x rout rcost
  change cmds.meter x ≤ M*(factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+
    (Procedure.tabSpan R N (x,x.2.2) P)^2+1)) at seq
  have sD : S ≤ D := (show S ≤ S^9 from by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _))
  have powD : S^9 ≤ D := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos P) _)
  have pD : P+1 ≤ D := (show P+1 ≤ (P+1)^2 from by simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.succ_pos P) (show 1 ≤ 2 by decide))).trans
    (Nat.le_mul_of_pos_left _ (pow_pos hs _))
  have hC : C ≤ (48*I+6)*D := by
    have hi := Nat.mul_le_mul_left I sD
    dsimp [C]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    omega
  have hR : ((R (x,x.2.2)).length+1)^9 ≤ 4^9*D := by
    have h := Nat.pow_le_pow_left hraw 9
    rw [Nat.mul_pow] at h
    exact h.trans (Nat.mul_le_mul_left _ powD)
  have hS : Procedure.tabSpan R N (x,x.2.2) P ≤ 6*(S*(P+1)) := by
    have hmul := Nat.mul_le_mul_right (P+1) hn
    have hle : S ≤ S*(P+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    unfold Procedure.tabSpan; omega
  have hS2 : (Procedure.tabSpan R N (x,x.2.2) P)^2 ≤ 36*D := by
    calc _ ≤ (6*(S*(P+1)))^2 := Nat.pow_le_pow_left hS 2
         _ = 36*(S^2*(P+1)^2) := by ring
         _ ≤ 36*D := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (by decide)))
  have dpos : 1 ≤ D := hs.trans_le sD
  have dZ : D ≤ Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hx := fields_read x
  have hv : C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1
      ≤ (48*I+4^9+43)*D := by
    simp only [Nat.add_mul] at hC ⊢
    norm_num at hR ⊢
    omega
  have hsum := Nat.mul_le_mul_left (N+1) hv
  rw [Nat.mul_left_comm (N+1) (48*I+4^9+43) D] at hsum
  change _ ≤ (48*I+4^9+43)*Z at hsum
  have hf : factorsP.meter x ≤ 4000*Z := hx.2.trans (Nat.mul_le_mul_left _ (sD.trans dZ))
  have hv' : factorsP.meter x+(N+1)*(C+((R (x,x.2.2)).length+1)^9+(Procedure.tabSpan R N (x,x.2.2) P)^2+1)
      ≤ overhead*Z := by dsimp [overhead]; simp only [Nat.add_mul] at hsum ⊢; omega
  have hc := seq.trans (Nat.mul_le_mul_left M hv')
  have hl := meter_litAddr copiesP x
  have cp := hx.1.trans (Nat.mul_le_mul_left 4000 (sD.trans dZ))
  have hhdr : addrMeter (litAddr copiesP) x ≤ hdr*Z := by
    have hsmall := Nat.le_mul_of_pos_right (layoutSize (.lit 0)) (dpos.trans dZ)
    dsimp [hdr]
    simp only [Nat.mul_assoc,Nat.add_mul]
    omega
  have hloop := meter_loopStmt (litAddr copiesP) cmds x
  change (blockPrinter mode).meter x ≤ 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) at hloop
  apply hloop.trans
  have hb : addrMeter (litAddr copiesP) x+cmds.meter x+1 ≤ (hdr+M*overhead+1)*Z := by
    rw [← Nat.mul_assoc] at hc
    simp only [Nat.add_mul,Nat.one_mul]; omega
  calc 10^20*(addrMeter (litAddr copiesP) x+cmds.meter x+1) ≤ 10^20*((hdr+M*overhead+1)*Z) := Nat.mul_le_mul_left _ hb
       _ = _ := by dsimp [Z,D,N,S]; ring

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalFragmentCost
section
/-! # Native per-box factor-template costs on the actual local packet

Local computation pays a polynomial in binary metadata widths. Repeated box copies are
represented by a single binary loop bound. The cost for assembling the factor list is a
ninth-degree polynomial in the size of the actual one-copy block, times its factor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- The local input passed to the factor at its original one-copy ordinal. -/
abbrev factorAt (b : BlockArg) (i : Fin b.2.2.factors.length) : Input :=
  ((prepare b).1,i.val,b.2.2.factors[i])

/-- Complete actual cost of preparing and printing a block. The bound on child calls is
separate from the encoded size, so directory traversal is never substituted into the clock
of a per-factor table printer. -/
theorem fragment_meter (mode : Pass) : ∃ K : ℕ, ∀ (b : BlockArg) (P : ℕ),
    (∀ i, (printer mode).meter (factorAt b i) ≤ P) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 := by
  obtain ⟨K₁,prep⟩ := prepareBlock_measured
  obtain ⟨K₂,print⟩ := blockPrinter_meter mode
  refine ⟨6*(K₁+K₂*8^9),fun b P child => ?_⟩
  let n := b.2.2.factors.length+1
  let S := (blockArgCode b).length+1
  let F := P+1
  have hc := print (prepare b) P child
  have hp := prep b
  change prepareBlock.meter b ≤ K₁*S^4 at hp
  change (blockPrinter mode).meter (prepare b) ≤ K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 at hc
  have hl := Nat.pow_le_pow_left (prepare_length b) 9
  change ((blockDataCode (prepare b)).length+1)^9 ≤ (8*S)^9 at hl
  have hs : S^4 ≤ S^9 := Nat.pow_le_pow_right (by dsimp [S]; omega) (by decide)
  have hpad : S^9 ≤ n*S^9*F^2 := by
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hF : 1 ≤ F^2 := Nat.one_le_pow _ _ (by dsimp [F]; omega)
    simpa only [Nat.one_mul,Nat.mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul_right (S^9) hn) hF)
  have a : prepareBlock.meter b ≤ K₁*(n*S^9*F^2) :=
    hp.trans (Nat.mul_le_mul_left _ (hs.trans hpad))
  have c : (blockPrinter mode).meter (prepare b) ≤ (K₂*8^9)*(n*S^9*F^2) := by
    apply hc.trans
    calc K₂*n*((blockDataCode (prepare b)).length+1)^9*F^2 ≤ K₂*n*(8*S)^9*F^2 := by gcongr
         _ = _ := by ring
  unfold fragment
  rw [Procedure.meter_congrFun]
  apply (Procedure.meter_comp _ _ b).trans
  calc 6*(prepareBlock.meter b+(blockPrinter mode).meter (prepare b)) ≤
        6*(K₁*(n*S^9*F^2)+(K₂*8^9)*(n*S^9*F^2)) := Nat.mul_le_mul_left _ (Nat.add_le_add a c)
       _ = _ := by dsimp [n,S,F]; ring

private theorem fragment_power (mode : Pass) (H j : ℕ) : ∃ K : ℕ, ∀ (W : ℕ) (b : BlockArg),
    (∀ i, (printer mode).meter (factorAt b i) ≤ H*(W+1)^j) →
    (fragment mode).meter b ≤ K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(W+1)^(2*j) := by
  obtain ⟨K,frag⟩ := fragment_meter mode
  refine ⟨K*(H+1)^2,fun W b child => ?_⟩
  let P := H*(W+1)^j
  have hp : P+1 ≤ (H+1)*(W+1)^j := by
    have hpow : 1 ≤ (W+1)^j := Nat.one_le_pow _ _ (by omega)
    dsimp [P]
    rw [Nat.add_mul,Nat.one_mul]
    omega
  apply (frag b P child).trans
  calc K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(P+1)^2 ≤
        K*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*((H+1)*(W+1)^j)^2 := by gcongr
       _ = _ := by rw [Nat.mul_pow,← pow_mul,Nat.mul_comm j 2]; ring

/-- The bound in the binary field width accommodates global identifiers of arbitrary
magnitude. Only the actual lengths of their transported words enter the local printer. -/
theorem fragment_meter_fields_width (mode : Pass) (A : ℕ) : ∃ C j : ℕ, ∀ (U : ℕ) (b : BlockArg),
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(U.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_fields_width mode A
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun U b hs hf => bound U.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite (factorAt b i) U (hs i) h.1 h.2

/-- At each fixed table arity and row bound, polynomially bounded binary scalars give a
polylogarithmic factor in the input order. The exponent in the block's own encoded size is
uniform over the three passes. -/
theorem fragment_meter_polynomial_fields (mode : Pass) (A B k : ℕ) : ∃ C j : ℕ, ∀ (n U : ℕ) (b : BlockArg),
    U ≤ B*(n+2)^k →
    (∀ i, ScalarFields (factorAt b i) U) →
    (∀ f ∈ b.2.2.factors, FactorFields f U ∧ f.TableBound A) →
    (fragment mode).meter b ≤ C*(b.2.2.factors.length+1)*((blockArgCode b).length+1)^9*(n.size+1)^j := by
  obtain ⟨H,j,perSite⟩ := printer_meter_polynomial_fields mode A B k
  obtain ⟨C,bound⟩ := fragment_power mode H j
  refine ⟨C,2*j,fun n U b hu hs hf => bound n.size b ?_⟩
  intro i
  have h := hf b.2.2.factors[i] (List.getElem_mem ..)
  exact perSite n U _ hu (hs i) h.1 h.2

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalSweepRows
section
/-! # Charging a whole native sweep by its actual factor-printer invocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- The uniform native clock for the complete compact sweep requires only a bound on
its individual fixed site-printer calls. No field or copied occurrence is expanded by
the compiler's directory traversal. -/
theorem sweepPrinter_rows_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ (i : Fin x.2.blocks.length) (k : Fin x.2.blocks[i].factors.length),
        (printer mode).meter (factorAt (visit x i x.2.blocks[i]) k) ≤ P) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^4*(sweepSpan x+1)^31 := by
  obtain ⟨F,frag⟩ := fragment_meter mode
  obtain ⟨S,sweep⟩ := sweepPrinter_meter mode
  let V := F*5^9
  refine ⟨S*(V+1)^2,fun x P hp => ?_⟩
  let t := sweepSpan x+1
  let H := V*(P+1)^2
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have child (i : Fin x.2.blocks.length) :
      (fragment mode).meter (visit x i x.2.blocks[i]) ≤ H*t^14 := by
    let b := x.2.blocks[i]
    have hb : b ∈ x.2.blocks := List.getElem_mem ..
    have hi := list_length_le_code Typed.factor b.factors
    have hw := code_le_of_mem blockCode hb
    have hn : b.factors.length+1 ≤ t := by
      dsimp only [t,sweepSpan,blockSpan]
      simp only [blockCode,prodCode,pairBits_length] at hw
      omega
    have ha := visit_arg_size x i b hb
    have hc := frag (visit x i b) P (hp i)
    change (fragment mode).meter (visit x i b) ≤
      F*(b.factors.length+1)*((blockArgCode (visit x i b)).length+1)^9*(P+1)^2 at hc
    calc (fragment mode).meter (visit x i b) ≤ _ := hc
      _ ≤ F*t*(5*t)^9*(P+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left F hn) (Nat.pow_le_pow_left ha 9))
      _ = H*t^10 := by dsimp only [H,V]; ring
      _ ≤ H*t^14 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide))
  have hb := sweep x H child
  have hz : 1 ≤ (P+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbig : H+1 ≤ (V+1)*(P+1)^2 := by
    rw [Nat.add_mul,Nat.one_mul]
    dsimp only [H]
    omega
  have hm := Nat.mul_le_mul_right (t^31) (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hbig 2))
  calc (sweepPrinter mode).meter x ≤ S*(H+1)^2*t^31 := hb
    _ ≤ S*((V+1)*(P+1)^2)^2*t^31 := hm
    _ = _ := by simp only [Nat.mul_pow,← pow_mul,Nat.mul_assoc,t]

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalSweepStatic
section
/-! # Mixed local-load and global-width clock for an entire private box sweep

Each visited factor receives only a fixed-size table and polynomially bounded
scalar fields. The actual table traversal pays degree thirty-one in the size
of the complete one-copy input and output directories. The resulting degree
in the local load is sixty-two, independent of the scalar printer's degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

set_option maxHeartbeats 1200000 in
private theorem sweep_product (a b s x L j d : ℕ) :
    a*(b*L^(j*d))^4*(s*x^2*L^j)^31 = a*b^4*s^31*x^62*L^(j*d*4+j*31) := by
  rw [mul_pow,mul_pow,mul_pow,pow_add]
  simp only [← pow_mul,Nat.reduceMul]
  ring

set_option maxHeartbeats 1200000 in
/-- The complete physical sweep handles arbitrary global identifier values when their
binary widths fit the supplied scale. All constants precede the directory and the order. -/
theorem sweepPrinter_meter_static_width (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      ParamsWidth params (B*L^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*L^e := by
  obtain ⟨F,d,hF⟩ := printer_meter_fields_width mode T
  obtain ⟨K,hK⟩ := sweepPrinter_rows_meter mode
  let Q := F*(3*B+2)^d
  let S := (300*(8*A+4)+8*A+8)*(B+1)
  refine ⟨(K+1)*(Q+1)^4*S^31,j*d*4+j*31+1,by dsimp [S]; positivity,by omega,?_⟩
  intro params D p M U L hL hs hstore hraw hu hp ht
  let V := visitMax U params
  let X := M+1
  have hOne : 1 ≤ L^j := Nat.one_le_pow _ _ hL
  have hwidth := visitMax_cube_width hu hp
  have hw : ((V+1)^3).size+1 ≤ (3*B+2)*L^j := by
    change ((V+1)^3).size+1 ≤ 3*(B*L^j)+2 at hwidth
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have row (i : Fin D.blocks.length) (k : Fin (D.blocks[i.val]'i.isLt).factors.length) :
      (printer mode).meter (factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k) ≤ Q*L^(j*d) := by
    let x := factorAt (visit (params,D) i (D.blocks[i.val]'i.isLt)) k
    have hh := visitMax_bounds U params
    have hfields := visit_fields D params hraw hh.1 hh.2 i k
    have hm := hF x ((V+1)^3) hfields.1 hfields.2
      (resolved_tableBound D ht _ (List.getElem_mem ..) _ (List.getElem_mem ..))
    apply hm.trans ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left hw d)).trans_eq ?_)
    simp only [Q,Nat.mul_pow,← pow_mul,Nat.mul_assoc]
  have hrun := hK (params,D) (Q*L^(j*d)) row
  have hsize := sweepSpan_static_width D p params hs hstore hraw hu hp
  have hspan : sweepSpan (params,D)+1 ≤ S*X^2*L^j := by
    apply hsize.trans
    calc (300*(8*A+4)+8*A+8)*(M+1)^2*(B*L^j) =
           (300*(8*A+4)+8*A+8)*B*X^2*L^j := by dsimp [X]; ring
         _ ≤ S*X^2*L^j := by dsimp only [S]; gcongr; omega
  have hR : 1 ≤ L^(j*d) := Nat.one_le_pow _ _ hL
  have hchild : Q*L^(j*d)+1 ≤ (Q+1)*L^(j*d) := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left hchild 4))
    (Nat.pow_le_pow_left hspan 31)
  calc (sweepPrinter mode).meter (params,D) ≤ _ := hrun
       _ ≤ _ := h
       _ = (K+1)*(Q+1)^4*S^31*(M+1)^62*L^(j*d*4+j*31) := sweep_product ..
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by omega))

/-- Specialization to polynomial numerical field values, including larger computed
parameters, gives a bound in the binary length of the global input order. -/
theorem sweepPrinter_meter_static (mode : Pass) (A T B j : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (params : Params) (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      ParamsBound params (B*(n+2)^j) → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (sweepPrinter mode).meter (params,D) ≤ C*(M+1)^62*(n.size+1)^e := by
  obtain ⟨C,e,hC,he,run⟩ := sweepPrinter_meter_static_width mode A T (B.size+j+1) 1
  refine ⟨C,e,hC,he,?_⟩
  intro params D p M U n hs hstore hraw hu hp ht
  have width (v : ℕ) (hv : v ≤ B*(n+2)^j) : v.size+1 ≤ (B.size+j+1)*(n.size+1)^1 := by
    have hb := CellMacro.Generator.size_of_polynomial_field hv
    rw [pow_one,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  exact run params D p M U (n.size+1) (by omega) hs hstore hraw (width _ hu)
    ⟨width _ hp.1,width _ hp.2.1,width _ hp.2.2⟩ ht

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportRowScale
section
/-! # Mixed local-load and global-bit-width clock for every actual subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram

/-- The true installed child of the native subtotal traversal has degree at most
62 in the local incidence load. The widths of the scalar identifiers and of each
announced subtotal enter only in a fixed polynomial in the separate bit scale. -/
theorem reportRow_meter_static_width (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U L : ℕ) (i : Fin D.reportedCounts.length),
      0 < L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U.size+1 ≤ B*L^j → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨G,_,hg⟩ := getVisitCount_meter_static_width A B j
  obtain ⟨S,s,_,_,hs⟩ := Local.sweepPrinter_meter_static_width .gadget A T (17*B) j
  obtain ⟨Q,q,hq⟩ := scalarRow_polylog (17*B) j
  obtain ⟨F,t,hf⟩ := terminalRow_polylog B j R k
  let P := (300*(8*A+4)+8*A)*B
  let C := P+G+Q+S+F+scopedGlue+1
  let e := j+j*30+s+q+t+1
  refine ⟨10^149*C,e,Nat.mul_pos (by norm_num) (Nat.succ_pos _),Nat.succ_pos _,?_⟩
  intro D p M U L i hL st store raw hu tables width
  let X := M+1
  let bs := D.reportedCounts[i]
  let c := D.visitCount
  let aux := (c+1)*(c+1)
  let params : Local.Params := (c,aux,i.val)
  let Z := X^62*L^e
  have hx : 1 ≤ X := Nat.succ_pos M
  have grow (b a : ℕ) (hb : b ≤ 62) (ha : a ≤ e) : X^b*L^a ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hx hb) (Nat.pow_le_pow_right hL ha)
  have pure (a : ℕ) (ha : a ≤ e) : L^a ≤ Z := by simpa only [pow_zero,one_mul] using grow 0 a (by decide) ha
  have one : 1 ≤ Z := by simpa only [pow_zero] using pure 0 (Nat.zero_le _)
  have hc := report_params_width D i raw
  have enlarge : 17*(U.size+1) ≤ (17*B)*L^j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu
  have hh : Local.ParamsWidth params ((17*B)*L^j) :=
    ⟨hc.1.trans enlarge,hc.2.1.trans enlarge,hc.2.2.trans enlarge⟩
  have hr : U.size+1 ≤ (17*B)*L^j := hu.trans (Nat.mul_le_mul_right _ (by omega))
  have heG := hg D p M U L hL st store raw hu
  have heS := hs params D p M U L hL st store raw hr hh tables
  have heQ := hq c L hL hh.1
  have heF := hf D p U L i hL raw hu (width _ (List.getElem_mem i.isLt))
  have heP : (Typed.directory D).length ≤ P*Z := by
    have hdir : (Typed.directory D).length ≤ blockSpan D := Nat.le_add_right ..
    apply hdir.trans ((blockSpan_static_width D p st store raw).trans ?_)
    calc (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) ≤ (300*(8*A+4)+8*A)*X^2*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = P*(X^2*L^j) := by dsimp only [P]; ring
         _ ≤ P*Z := Nat.mul_le_mul_left _ (grow 2 j (by decide) (by dsimp [e]; omega))
  have g : getVisitCount.meter D ≤ G*Z := heG.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 60 (j*30) (by decide) (by dsimp [e]; omega)))
  have sw : (Local.sweepPrinter .gadget).meter (params,D) ≤ S*Z := heS.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 62 s (by decide) (by dsimp [e]; omega)))
  have scalar : gadgetRectangle.meter c+gadgetInit.meter c ≤ Q*Z := heQ.trans
    (Nat.mul_le_mul_left _ (pure q (by dsimp [e]; omega)))
  have term : Finish.printer.meter (0,aux,c,bs) ≤ F*Z := heF.trans
    (Nat.mul_le_mul_left _ (pure t (by dsimp [e]; omega)))
  have glue : scopedGlue ≤ scopedGlue*Z := Nat.le_mul_of_pos_right _ one
  have charge : (Typed.directory D).length+scopedGlue+rowCharge D i bs+1 ≤ C*Z := by
    change (Typed.directory D).length+scopedGlue+
      (getVisitCount.meter D+gadgetRectangle.meter c+gadgetInit.meter c+
        (Local.sweepPrinter .gadget).meter (params,D)+Finish.printer.meter (0,aux,c,bs))+1 ≤ _
    dsimp only [C]; simp only [Nat.add_mul,Nat.one_mul]
    omega
  apply (reportRow_meter_components D i).trans
  rw [show (10^149*C)*(M+1)^62*L^e = 10^149*(C*Z) by dsimp [Z,X]; ring]
  exact Nat.mul_le_mul_left _ charge

/-- If every raw scalar is polynomial in a numeric size parameter, its binary
width condition follows from the size of that parameter. -/
theorem reportRow_meter_static (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U n L : ℕ) (i : Fin D.reportedCounts.length),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U ≤ B*(n+2)^j → n.size+1 ≤ L → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨C,e,hC,he,h⟩ := reportRow_meter_static_width A T (B.size+j+1) 1 R k
  refine ⟨C,e,hC,he,fun D p M U n L i st store raw hu hL tables widths =>
    h D p M U L i (by omega) st store raw ?_ tables widths⟩
  have hh := size_of_polynomial_field hu
  rw [pow_one,Nat.add_mul,Nat.one_mul,Nat.add_mul]
  have h₁ := Nat.le_mul_of_pos_right B.size (by omega : 0 < L)
  have h₂ := Nat.mul_le_mul_left j hL
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSubtotalPhysicalCost
section
/-! # Physical running time for all subtotal descriptors

The native procedure resolves the cell's box tables and emits the prefix
and digit guards for each supplied report. Static one-copy mass bounds its
input and output lengths. Binary field widths and the fixed size of each
factor table control the local computations independently of the cell load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator

/-- Quadratic output length using only the bit width of the fields. This also
covers global addresses that grow with the stretching parameter. -/
theorem program_output_width (D : Directory) (p : ℕ) {A M V G g L : ℕ}
    (hs : D.StaticBounds A M) (hc : D.CompactFields p V) (hw : V.size+1 ≤ G*L^g) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*3^3 : ℕ).size+6)*G)*(M+1)^2*L^g := by
  have hv : V ≤ 1*(V+2)^1 := by simp
  have h := D.program_serialized_length_le p hs hc hv
  apply h.trans
  calc _ ≤ _*(G*L^g) := Nat.mul_le_mul_left _ hw
       _ = _ := by simp only [Nat.one_add]; ring

private theorem collect_rows (A B j G g C e : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ i : Fin D.reportedCounts.length, reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  let J := max (max j g) e + 1
  let Cin := 300*(8*A+4)*B
  let Cout := 16^4*64^9*directoryMassCoefficient A*((10000*3^3 : ℕ).size+6)*G
  let Q := A+Cin+Cout+C
  obtain ⟨K,hK⟩ := subtotalGuards_meter_of_rows Q 62 J (by decide)
  refine ⟨K+1,J*9,by omega,by dsimp [J]; omega,?_⟩
  intro D p M E U V L hs hm hr hc hL hU hV hrows
  let X := M+E+1
  have hM : M+1 ≤ X := by dsimp [X]; omega
  have hj : j ≤ J := by dsimp [J]; omega
  have hg : g ≤ J := by dsimp [J]; omega
  have he : e ≤ J := by dsimp [J]; omega
  have widen {b d t : ℕ} (hb : b ≤ Q) (ht : t ≤ J) :
      b*(M+1)^d*L^t ≤ Q*X^d*L^J :=
    Nat.mul_le_mul (Nat.mul_le_mul hb (Nat.pow_le_pow_left hM _)) (Nat.pow_le_pow_right hL ht)
  apply (hK D p X L (by omega) hL ?_ ?_ ?_ ?_).trans
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · exact hs.reports.trans (Nat.mul_le_mul (by dsimp [Q]; omega) hM)
  · apply (typed_directory_length D p hr).trans
    have hp := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hU
         _ = Cin*(M+1)^2*L^j := by dsimp [Cin]; ring
         _ ≤ _ := widen (by dsimp [Q]; omega) hj
  · exact (program_output_width D p hs hc hV).trans (widen (by change Cout ≤ Q; dsimp [Q]; omega) hg)
  · exact fun i => (hrows i).trans (widen (by dsimp [Q]; omega) he)

/-- The complete native subtotal pass has degree sixty-three in the local
load. The global identifiers and each individual report enter only through
their binary widths. The constants precede every directory and every order. -/
theorem subtotalGuards_meter_static_width (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) → (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨C,e,_,_,hr⟩ := reportRow_meter_static_width A T B j R k
  obtain ⟨K,t,hK,ht,h⟩ := collect_rows A B j G g C e
  refine ⟨K,t,hK,ht,fun D p M E U V L hs hm raw hc hL hu hv tables digits =>
    h D p M E U V L hs hm raw hc hL hu hv (fun i => hr D p M U L i hL hs hm raw hu tables digits)⟩

/-- For the contiguous little-endian count bank, the numerical count cap's
bit length gives the report width uniformly, including the zero-width case. -/
theorem subtotalGuards_meter_countFields (A T B j G g R k : ℕ) :
    ∃ K t : ℕ, 0 < K ∧ 0 < t ∧ ∀ (D : Directory) (p M E U V L base gadgets cap : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → D.CompactFields p V →
      1 ≤ L → U.size+1 ≤ B*L^j → V.size+1 ≤ G*L^g → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      D.reportedCounts = DiagonalTallyCellReports.countFields base gadgets (Nat.clog 2 (cap+1)) →
      cap.size ≤ R*L^k →
      (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D ≤ K*(M+E+1)^63*L^t := by
  obtain ⟨K,t,hK,ht,h⟩ := subtotalGuards_meter_static_width A T B j G g R k
  refine ⟨K,t,hK,ht,fun D p M E U V L base gadgets cap hs hm hr hc hL hu hv tables layout width =>
    h D p M E U V L hs hm hr hc hL hu hv tables ?_⟩
  intro bs hb
  rw [layout] at hb
  rwa [DiagonalTallyCellReports.countField_length _ _ _ hb, Finish.countWidth_eq]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end
