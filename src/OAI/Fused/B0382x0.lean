-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.CubeScatterArenaAllocation
import OAI.Fused.B0368x1
import OAI.Fused.B0320x0
import OAI.Fused.B0252x0
import OAI.Fused.B0250
import OAI.Fused.B0270x0
import OAI.Fused.B0368x2
import OAI.Fused.B0294x2
import OAI.Fused.B0320x1

-- SOURCE OAI.Computability.BorderVNP.CubeScatterArenaDelivered
section
/-! # The delivered declaration and row streams at the actual owned scanner's ABI -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube CubeHeaderInstall

/-- The decoded secondary declaration array precedes all three arrays written by
the weight and group-owner passes. This gives the concrete separation for
reading the declared widths from the shared writer's source RAM. -/
theorem Layout.declaration_before_schedule (a : Layout) (axes : a.header.a = a.n+1) :
    a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤
      min a.groupWeights (min a.teamTotals a.ownerBase) := by
  have stat : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes]; omega
  have bp : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,_,_⟩ := a.source_order
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  unfold Layout.groupWeights Layout.teamTotals Layout.ownerBase
  simp only [Layout.teamTotals,Layout.groupWeights]
  omega

/-- A length-only cube lookup arena installed at the first fresh address cannot
overwrite any of the actual directed symbol pair views. -/
theorem Layout.orderedViews_before_tables (a : Layout) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.stop := by
  rw [Nat.mul_comm a.pairStride]
  exact a.separated.2.2.2.2.1.le.trans a.separated.2.2.2.2.2

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- Every word needed by the row invariant survives the real signed installer,
using the same arena as the row's packet, singleton, and vertex directories. -/
theorem TeamHistory.install_scanner_source (hist : TeamHistory w) (ar : CubeArena.Layout)
    (team axis selectors : ℕ) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (frameLow : readings hist.pub 0+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1) :
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let scan := ar.scanner (readings hist.pub 0) team axis selectors
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ∀ j ∈ TeamRowSources.source scan ar.powerBase ar.n, mem j = hist.history.val.2.2 j := by
  intro frame idBase scan fit fields es out mem run j hj
  exact TeamHistory.install_before hist frame idBase id fit fields run j
    (ar.scanner_source_lt _ team axis selectors frameLow axes hj)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Exact initial selector and crossing residency in the full protected source set
used by the physical strict-side program. This applies to either oriented view
of a co-located or remotely delivered symbol pair. -/
theorem SharedWriters.owned_sources (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (ar : CubeArena.Layout) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (groups : g.groups = ar.header.d) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let protectedWords := TeamRowSources.source (TeamRowPrepare.Layout.ofShared g team.val) ar.powerBase a
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident protectedWords mem base sel ∧
        Resident protectedWords mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel frame idBase protectedWords fit fields es out mem run
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  obtain ⟨sels,cross⟩ := writer.scanner_streams symbols select pass supply single emits p high frame idBase id
    arena fit fields run
  have lift {ptr : ℕ} {bs : List Bool} (read : Resident (pairRegion g) mem ptr bs) : Resident protectedWords mem ptr bs := by
    apply TeamRowSources.resident_views
    simpa only [pairRegion,TeamRowPrepare.Layout.ofShared,pow_two] using read
  exact ⟨lift sels,lift cross⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
section
/-! # Static scanner inputs survive the actual shared writer, scheduler, and transmission

The immutable frame, declaration, powers and owner words lie before the
transmission records. The public scheduler writes beyond the records, and
the actual delivery histories preserve every low address up to the read extent.
The shared emitter changes one low word, publishing the count at frame 13.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.TeamRowSources

/-- Every static word of the row scanner outside the directed pair buffers precedes
the public routing records. This includes all claims, header fields, owner words and powers. -/
theorem Layout.scanner_before_pair_directory (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.pairDirectory := by
  have decl : ar.header.header+13+2*(ar.header.d*ar.header.d*(ar.n+1))+(ar.n+1) = ar.header.packetBase := by
    simp [CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
  have high : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vert : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,owners,_⟩ := ar.source_order
  have recordsHigh : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((claim|owner)|(((prim|head)|power)|view))
  all_goals first | exact False.elim (staticWord view) | rcases ‹_ ∧ _› with ⟨lo,hi⟩; omega

/-- In particular all static scanner words precede the seven-word routing table. -/
theorem Layout.scanner_before_records (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.records := (ar.scanner_before_pair_directory frame team axis selectors frameLow axes hj staticWord).trans_le
      ((show ar.pairDirectory ≤ ar.hostDirectory from Nat.le_add_right ..).trans (Nat.le_add_right ..))

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer's poststate is preserved at each address below the routing
records all the way through the real per-team return. The region includes the
published row count and every immutable scanner input other than the delivered views. -/
theorem ReturnedDelivery.returned_before_records (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) :
    readings (H u).history.val.2.2 x = f.before u x := by
  have before (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      x < f.table.base a := by
    rcases kind with rfl | rfl | rfl | rfl <;> rw [table] <;>
      simp only [CubeArena.Layout.table,TableLayout.reserve,TableLayout.base] <;> omega
  have outside (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      ¬ f.table.contains a x := fun inside => (Nat.not_le_of_gt (before a kind)) inside.1
  have init := (f.image u).outside x (outside _ (Or.inl rfl)) (outside _ (Or.inr (Or.inl rfl)))
    (outside _ (Or.inr (Or.inr (Or.inl rfl)))) (outside _ (Or.inr (Or.inr (Or.inr rfl))))
  have xo : x < f.table.ordinals := before .ordinals (Or.inr (Or.inl rfl))
  have extent : x < f.table.readExtent (pins u) :=
    xo.trans_le ((Nat.le_add_right _ _).trans (f.table.readExtent_bounds _).1)
  have kept := (f.placed u).before_low (i := (H u).count) le_rfl extent
  rw [(H u).output]
  exact (congrArg Fin.val kept).trans init

/-- Every low field except the emitter's count is preserved from immediately
before the shared writer to the actual returned team memory. -/
theorem SharedWriters.returned_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) (other : x ≠ g.frame+13) :
    readings (H u).history.val.2.2 x = src u x := by
  have records : g.records = ar.records := writer.records.symm.trans (congrArg TableLayout.records table)
  have below : x < g.address g.dataCount := by unfold SharedRows.Layout.address; rw [records]; omega
  exact (f.returned_before_records ar frame count table u x low).trans
    ((writer.emitted u).outside x other (Or.inl below))

/-- The low field changed by the shared emitter contains its actual full row count
at the end of transmission. -/
theorem SharedWriters.returned_count (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (low : g.frame+13 < ar.records) :
    readings (H u).history.val.2.2 (g.frame+13) = g.dataCount+g.groups.choose 2 :=
  (f.returned_before_records ar frame count table u _ low).trans (writer.emitted u).count

/-- The complete value of every immutable scanner input at transmission return:
the count is the actual emitted count, and every other static operand is exactly
the shared writer's input word. -/
theorem SharedWriters.returned_scanner_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (count team axis selectors : ℕ) (table : f.table = ar.table g.frame count)
    (u : Fin (R+1)) (frameLow : g.frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ TeamRowSources.source (ar.scanner g.frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    readings (H u).history.val.2.2 j = if j = g.frame+13 then g.dataCount+g.groups.choose 2 else src u j := by
  have before := ar.scanner_before_records _ team axis selectors frameLow axes hj staticWord
  by_cases eq : j = g.frame+13
  · subst j
    exact (writer.returned_count ar _ _ table u before).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq]
    exact writer.returned_static ar _ _ table u _ before eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterWriterSources
section
/-! # The shared row writer reads the declaration and owners of the actual group schedule

Between the native weight schedule and the shared writer, the signed evaluator
fills cell-bank records, the label-pair classification directory and data
delivery rows. Those writes leave the earlier owner words and the complete
dense declared table intact. The data writer additionally publishes its row
count in the primary frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.CubeLengths RoutingISA.Transmission BorderVNP.Cube
open BorderVNP.Cube.Physical

variable {n blocks K h w R : ℕ}

private theorem public_image_word (ar : CubeArena.Layout) (original : ℕ → ℕ) (pub : Arg → Word w)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) (rows : data.output = ar.records)
    (j : ℕ) (low : j < ar.pairDirectory) (other : j ≠ (pub 0).val+13) :
    readings (DataWriter.publish data pub afterPairs) j = original j := by
  have hostAfter : ar.pairDirectory ≤ ar.hostDirectory := Nat.le_add_right _ _
  have rowsAfter : ar.hostDirectory ≤ ar.records := Nat.le_add_right _ _
  have cc := cells.written_outside original cells.cells j (Or.inl (cellDir ▸ low.trans_le hostAfter))
  have pp := storedPairs.outside j (Or.inl (pairDir ▸ low))
  have dd : DataWriter.publish data pub afterPairs j = afterPairs j := by
    unfold DataWriter.publish
    rw [Function.update_of_ne other]
    exact Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (rows ▸ (low.trans_le hostAfter).trans_le rowsAfter))
  exact (congrArg Fin.val dd).trans (pp.trans ((congrFun storedCells j).trans cc))

/-- The post-schedule source table and owner words actually survive the three public
writer stages preceding the shared writer. The finite storage bounds come from
the same concrete arena as the native scanner. -/
theorem SymbolFrame.after_public_writers (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (original : ℕ → ℕ) (symbols : SymbolFrame g original blocks K h decl owners)
    (pub : Arg → Word w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory)
    (rows : data.output = ar.records) :
    SymbolFrame g (readings (DataWriter.publish data pub afterPairs)) blocks K h decl owners := by
  have claimEnd : g.lengths+ar.header.d*ar.header.d*(n+1) ≤ ar.header.packetBase := by
    simp only [claim,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,dimensions]
    omega
  have headerBefore : ar.header.header+13 ≤ ar.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vertexHigh : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,ownersHigh,_⟩ := ar.source_order
  have pairAfter : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  have preserve (j : ℕ) (hj : (g.lengths ≤ j ∧ j < g.lengths+ar.header.d*ar.header.d*(n+1)) ∨
      (g.owners ≤ j ∧ j < g.owners+ar.header.d)) :
      readings (DataWriter.publish data pub afterPairs) j = original j := by
    have safeWord : (pub 0).val+13 < j ∧ j < ar.pairDirectory := by
      change (pub 0).val+112 ≤ _ at frame
      rcases hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · rw [claim] at lo; omega
      · rw [ownerDir] at lo hi; omega
    exact public_image_word ar original pub cells pairs data afterCells afterPairs storedCells storedPairs
      cellDir pairDir rows j safeWord.2 (Ne.symm safeWord.1.ne)
  refine ⟨⟨symbols.groups,symbols.axes,symbols.axis,?_,symbols.selectors⟩,?_⟩
  · intro x y i
    let k := entryOrder ar.header.d (n+1) ((x,y),i)
    have cap : k.val < ar.header.d*ar.header.d*(n+1) := k.isLt
    exact (preserve _ (Or.inl ⟨Nat.le_add_right _ k.val,Nat.add_lt_add_left cap _⟩)).trans (symbols.stored x y i)
  · intro x
    exact (preserve _ (Or.inr ⟨Nat.le_add_right _ x.val,Nat.add_lt_add_left x.isLt _⟩)).trans (symbols.owners x)

/-- Read the symbol frame directly from the return of the data writer in any actual
execution of all three public stages. The proof obtains their memory images from
native runs and determinism, without assuming a formula for an intermediate RAM. -/
theorem SymbolFrame.at_shared_writer (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (cells : CellBanks.Layout)
    (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w} {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (symbols : SymbolFrame g (readings m₀) blocks K h decl owners)
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      SymbolFrame g (readings m₃) blocks K h decl owners := by
  intro data field72 teams stride room separate fits rows
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  have last := (dataRun.unique_of_deterministic (by decide) rd).2.2
  rw [last]
  exact symbols.after_public_writers ar g decl owners _ pub cells pairs data m₁ m₂ c.2 p.2.image dimensions
    claim ownerDir frame cellDir pairDir rows

/-- All three actual public writer returns preserve every earlier word other than the
frame count. This includes the cube installer pointers and all native scanner operands,
independently of the declaration or selectors they encode. -/
theorem public_writer_word (ar : CubeArena.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w}
    {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      ∀ j < ar.pairDirectory, j ≠ (pub 0).val+13 → m₃ j = m₀ j := by
  intro data field72 teams stride room separate fits rows j low other
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  rw [(dataRun.unique_of_deterministic (by decide) rd).2.2]
  exact Fin.ext (public_image_word ar _ pub cells pairs data m₁ m₂ c.2 p.2.image cellDir pairDir rows j low other)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionLocalTape
section
/-! # Reconstructing the entire actual local transmission tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private index_covered from OAI.Fused.B0301x0
open private receivedWord_at from OAI.Fused.B0368x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem sharedHere_fields {r : Range w} {self : Word w} (mode : r.selected self = some (some .sharedHere)) :
    r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  by_cases tag : r.kind = 0 <;> by_cases data : r.kind = 1 <;>
    by_cases left : self = r.teamA <;> by_cases same : r.teamA = r.teamB <;> by_cases right : self = r.teamB <;>
    simp_all [Range.selected,Range.bank,decision,Decision.role]

/-- All actual local transmission choices are exactly the co-owned slots of
the returned row words. Neither a remote bit nor any literal or substituted
data bit can insert an additional chronological guess. -/
theorem SharedWriters.recovered_local_tape (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (dataCount : (D.directory pp lp).length = g.dataCount)
    (u : Fin (R+1)) :
    (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  have round : tableChoiceBits (H u).rows (H u).team (H u).bits (H u).count = List.ofFn (H u).word.val :=
    tableChoiceBits_decodeChoices (H u).rows (H u).team (List.ofFn (H u).word.val) (by simp)
  apply ((H u).stream.trans round.symm).trans
  apply (tableChoiceBits_eq_iff_slot_eq ..).mpr
  intro i hi mode j hj
  obtain ⟨tag,self,same⟩ := sharedHere_fields mode
  have shared : g.dataCount ≤ i := by
    by_contra! data
    have one := (f.placed u).columns.kind ⟨i,dataCount.symm ▸ data⟩
    have eq := congrArg Fin.val (one.symm.trans tag)
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow f.word.ne' (by decide : 1<2))] at eq
    omega
  have reach : i < f.table.count := (f.fullCount u) ▸ hi
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ reach)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) reach
  rw [← f.ranges u] at ha hb width
  have first : (f.row i).first = u.val := ha.symm.trans ((congrArg Fin.val self).symm.trans (f.bank u).team)
  have second : (f.row i).second = u.val := hb.symm.trans ((congrArg Fin.val same).symm.trans (ha.trans first))
  have inside : j < (f.row i).width := hj.trans_eq width
  have idx : i = sharedIndex g sym := index
  rw [idx] at first second inside ⊢
  have digit := writer.local_digit u hxy hy first second inside
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view x y) (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view x y+j)).val=1)) ueq.symm).trans read.symm)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRecovery
section
/-! # Recovering the whole exterior and every local route tape

The returned data and shared words identify every physical hop, including
the opposite leg through its native relay. The startup header copies and
routing padding checks account for every other bit of every exterior block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {dst ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Every exterior hop, with arbitrary block, orientation and ordinal, is the
bit of the appropriate recovered shared row or its genuine data source. -/
theorem SharedWriters.returned_hops {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (u v : Fin (R+1)) (p : Hop L.three L.width u v) :
    let value := G.assignedRows guess D pp lp (fun k : Fin f.table.count => assignedShared g (f.receivedRows g group) k.val)
    (L.exteriorEquiv ext).hop u v p = f.table.recordPayload f.row value (min u p.1) (max u p.1) p.2.val := by
  intro value
  obtain ⟨i,j,inside,ord,ends,code⟩ := f.table.hop_record f.row f.rowsFit f.teams f.widths value p
  exact (writer.returned_record_value frame dataCount guess sub p i j inside ends ord.symm).trans code.symm

/-- The genuine state at the start of the common header copies, and the actual
copy returns. This stage executes before the scheduler is populated. -/
structure ReturnedHeaders (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Base of the prepared substitution array at startup. -/
  ibase : Fin (R+1) → ℕ
  /-- Base of the installed signed header fields. -/
  hbase : Fin (R+1) → ℕ
  /-- Base of the packed reference input. -/
  starbase : Fin (R+1) → ℕ
  /-- Destination of the physical common-header copy. -/
  dest : Fin (R+1) → ℕ
  /-- Actual argument bank passed to each native header reader. -/
  args : Fin (R+1) → Arg → Word w
  /-- Team opcode macros available to the executing machine. -/
  macros : Fin (R+1) → TeamOpcode.Macros w 8
  /-- Registers on entry to the native header-copy routine. -/
  regs : Fin (R+1) → Bank w
  /-- RAM immediately before the native copy. -/
  input : Fin (R+1) → Memory w
  physical : ∀ u, (G.processorFields u pin ext (ibase u) (hbase u) (starbase u)).ContainsInput (input u)
  resident : ∀ u, (G.transferFrame u L.header (dest u)).At (readings (args u)) (readings (input u))
  room : ∀ u, (G.transferFrame u L.header (dest u)).Fits w (args u 0).val
  /-- The actual returning event trace and final registers and RAM. -/
  returned : ∀ u, Returns readBroadcast (args u) (macros u) (regs u) (input u)

variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {guess : Fin (R+1) → ℕ → Bool}

/-- From any actual family of returning native routes and header checks,
recover the unique exterior assigned to its shared words and forced deliveries.
The statement also recovers every full chronological local transmission tape
and the actual common header in every startup destination bank. -/
theorem SharedRoutePrepared.recover
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
        (f.table.recordPayload f.row (G.assignedRows guess D pp lp
          (fun k => assignedShared g (f.receivedRows g group) k.val))) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices =
          tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have sub (u : Fin (R+1)) : Pins.SubstitutionAt (PL u) (guess u) (H u).initial := by
    intro j hj
    have image := (real u).2.2.1
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have eq := image.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext eq).trans (input.substituted u j hj)
  let A u := TransferBank.ofScheduled (pub u) u (ib u) (hb u) (sb u) (dst u) input.teams input.widths
    (real u).2.2.1 input.allocated input.ordered (input.base u) (input.fields u) (input.frame u) (input.fit u)
    (input.capacity u) (input.physical u) (input.inputBefore u)
  have padding : ∀ k, (L.exteriorEquiv ext).padding k = false := by
    apply (transfer_padding_iff f.word A).mp
    intro u v diff
    have zero := (real u).2.2.2.2.2.2.2.1 v (fun eq => diff (Fin.ext eq.symm))
    change (G.transferFrame u L.header (dst u)).ZeroFrom (readings (H u).initial)
      ((G.transferFrame u L.header (dst u)).usedPrefix (input.fit u) L.width v) v
    rw [input.widths]
    exact zero
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input f.word header.physical header.resident header.room header.returned
  let pay := f.table.recordPayload (N := R+1) f.row (G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val))
  have check : Checks L.three L.width fixed (JointHeader.headerBits (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..)) (fun _ _ _ => false) pay (L.exteriorEquiv ext) :=
    ⟨common,(JointHeader.observed_bits ..).symm,fun u v p _ => writer.returned_hops frame dataCount guess sub u v p,
      fun u v p => ((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p),padding⟩
  refine ⟨H,f,ft,fr,writer,(JointHeader.exterior_unique L fixed _ _ _ pay ext).mp check,?_⟩
  intro u
  exact ⟨(real u).1,copied u,(real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
