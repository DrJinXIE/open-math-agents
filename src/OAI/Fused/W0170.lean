-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0120
import OAI.Fused.W0152
import OAI.Fused.W0133
import OAI.Fused.W0132
import OAI.Fused.W0102
import OAI.Fused.W0024
import OAI.Fused.W0136
import OAI.Fused.W0093
import OAI.Fused.W0050
import OAI.Fused.W0124
import OAI.Fused.W0069

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenCompiledHistory
section
/-! # Reading the selected outer history's complete executable site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs FrozenTape EnrichedOuter
open InheritedBank VPVNP.VerifierNetwork
open private transferChoice from OAI.Fused.W0102
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget)

/-- The complete state read at one attained physical boundary. Its saved width columns and
immutable rows describe the same executable program at the same physical site. -/
structure TapeReads (base : Format) {t : ℕ} (a : admitted t) (p : Site.Programs a.val.pack.layout)
    (y : ProgramSchemas.outerPins S start w base t → Bool) : Prop where
  widths : Boundary.WidthReads a.val p (y ∘ Sum.inl)
  tape : (ProgramSchemas.epoch S start w base t).schema.Image (y ∘ Sum.inr)
    (a.val.rows.site.trans Fin.valEmbedding) (fun v => (p v).program)

variable (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 "outer" => ProgramSchemas.outerPins S start w base

variable (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (y : ProgramSchemas.stagePins S start w base t S.rounds → Bool)

/-- The minimizing post-frame returns the selected root's exact private program and numeric
owner keys through its port flattening and its boundary rectangle. -/
theorem tapePost_reads (rows : (A).epoch.F.SiteRows) (number : e.Entry → ℕ)
    (q : (A).epoch.F.Hist ((A).epoch.run c).flat)
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (root : (A).RootWidthReads rows number c old q (y ∘ Sum.inl))
    (image : (ProgramSchemas.stage S start w base t S.rounds).schema.Image (y ∘ Sum.inr)
      ((((A).returned c).run.root q).val.names.sites.trans Fin.valEmbedding) (fun v => ((A).rootPrivate rows c old number q v).program)) :
    TapeReads base ((A).epoch.term c q) ((A).epoch.privatePrograms rows c old number q)
      ((C.tapePost base t ht).eval (Sum.elim x y)) := by
  let previous := fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
  have hw : (C.tapePost base t ht).eval (Sum.elim x y) ∘ Sum.inl =
      (A).widthPost.eval (Sum.elim previous (y ∘ Sum.inl)) := funext (ProgramSchemas.forwardRoot_post _ x y)
  constructor
  · rw [hw]
    constructor
    · funext j
      have oldWords : (fun z : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
          previous (z.1,.inl z.2)) = childWords c := funext fun z => congrFun (child z.1).geometry z.2
      change (A).widthPost.eval (Sum.elim previous (y ∘ Sum.inl)) (.inl j) =
        (A).post.eval (Sum.elim (childWords c) (((A).returned c).run.root q).val.words) j
      rw [(A).widthPost_geo,oldWords,root.geometry]
    · exact fun b => (A).widthPost_covers rows c old number q previous (y ∘ Sum.inl) b (root.covers b)
  · have tape : (C.tapePost base t ht).eval (Sum.elim x y) ∘ Sum.inr = y ∘ Sum.inr :=
      funext (ProgramSchemas.forwardRoot_tape _ x y)
    rw [tape]
    change (ProgramSchemas.stage S start w base t S.rounds).schema.Image (y ∘ Sum.inr)
      ((((A).returned c).rows q).site.trans Fin.valEmbedding) (fun v => ((A).rootPrivate rows c old number q v).program)
    rw [((A).returned c).rows_eq q]
    exact image

variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ)
local notation3 (prettyPrint := false) "inv" => WidthInvariant (S := S) (bits := bits) (budget := budget)
  (start := start) (w := w) header leaf B
local notation3 (prettyPrint := false) "steps" => C.tapeSteps base header leaf wr hm
local notation3 (prettyPrint := false) "names" => C.privateSiteRows leaf seeds

variable {σ : Type} [Fintype σ] (f : Frame σ (ProgramSchemas.outerPins S start w base 0)) (input : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (initial : Site.Programs seed.val.pack.layout)
    (small : (PortTable.mk _ leaf header).Widths bits w) (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (hook : HookRoom S T w B) (basePorts : header.Reads seed.val.pack.layout seed.val.rows.site leaf)
    (baseCap : SiteCap seed.val.route initial.bankFields true B) (startRead : TapeReads base seed initial (f.eval input))

include small room hook basePorts baseCap startRead in
/-- Every native history reads its full executable program at the physical owner row,
including the returned geometry, both width columns and the ordered frozen records. -/
theorem tape_pack_read (n : ℕ) (hn : n≤T) (q : (packHistory seed C.machine.epoch n).Index) :
    TapeReads base ((packHistory seed C.machine.epoch n).term q)
      (C.machine.historyPrivatePrograms names number seed initial n hn q)
      (output steps n hn (repeatLeaf (fan S) f n) input (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (pr : Site.Programs a.val.pack.layout) (z : outer t → Bool) :=
    inv t a pr ∧ TapeReads base a pr z
  have bottom : read 0 seed initial (f.eval input) :=
    ⟨⟨basePorts,by simpa only [pow_zero,one_mul] using baseCap⟩,startRead⟩
  apply (C.machine.private_pack_output seed steps names number read f input initial bottom ?_ n hn q).2
  intro t ht c programs y child
  let E := C.machine t ht
  let x := fun z : Fin (fan S) × outer t => y z.1 z.2
  let test (a : admitted (t+1)) (pr : Site.Programs a.val.pack.layout)
      (g : Machine.Guess S start (fun _ _ => w) t → Bool) :=
    read (t+1) a pr (fun j => (steps t ht).eval (Sum.elim x g) (.inl j))
  have localRead (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (names t ht) c programs number j) ((E.run c).word E.room j) := by
    let epochCompilation := C.atLevel t ht
    let mass := S.publicProgramFactor^t*B
    let bound := widthBudget S mass
    have caps (i) : SiteCap (c i).val.route (programs i).bankFields true mass := (child i).1.2
    have hmass : 0 < mass := (Nat.add_pos_left (by decide : 0<1) _).trans_le
      (caps ⟨0,pow_pos S.positiveFanIn _⟩ 1)
    have fits (i) (hi : i≤S.rounds) : 2*bound i < 2^w :=
      (Nat.mul_le_mul_left 2 (widthBudget_horizon S B ht hi)).trans_lt room
    have first := fits 0 (Nat.zero_le _)
    have one : 1 < 2^w := by
      have positive : 0<bound 0 := widthBudget_pos S hmass 0
      omega
    have leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
        Fin (hopCount S.budget S.radius)))*mass < 2^w := by
      simp only [bound,widthBudget,pow_zero,one_mul] at first
      omega
    have root := C.stage_root_read base t ht header leaf wr seeds c programs x mass hm number
      (fun i => (child i).2.widths) (fun i => (child i).2.tape) (fun i => (child i).1.1) small caps hmass
      leafFit one (fun i => fits _ i.isLt) (hook t ht) j
    let pre := C.tapePre base t ht (prepHeader t header) (wr.initial t ht)
    let nodes := C.stageSteps base header leaf wr hm t ht
    let guess := (E.run c).word E.room j
    let rootBits := fun z => (flatEpoch nodes).eval (Sum.elim (pre.eval x) guess) (.inl z)
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact epochCompilation.widthReturn_ports c j _ _ root.widths.ports
    · have next := E.privatePrograms_bankCap (names t ht) number c programs true mass caps j
      simpa only [mass,pow_succ',Nat.mul_assoc] using next
    · change TapeReads base (E.term c j) (E.privatePrograms (names t ht) c programs number j)
        (fun z => (wrappedEpoch pre nodes (C.tapePost base t ht)).eval (Sum.elim x guess) (.inl z))
      rw [wrappedEpoch_state]
      exact C.tapePost_reads base t ht c programs x rootBits (names t ht) number j
        (fun i => (child i).2.widths) ⟨root.widths.geometry,root.widths.widths⟩ root.tape
  have eqn : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test eqn
    (E.privatePrograms (names t ht) c programs number) ((E.run c).word E.room) localRead

include small room hook basePorts baseCap startRead in
/-- The flattened terminal directory on the actual chosen outer histogram reads the
complete private program of each terminal site and the zero widths of vacant rows. -/
theorem terminal_tape_read (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output steps T le_rfl (repeatLeaf (fan S) f T) input (C.machine.packBits seed T le_rfl q)
    let p := C.machine.terminalPrivatePrograms names number seed initial q
    (y ∘ Sum.inl) ∘ Sum.inl = a.words ∧
      (∀ b, Covers a.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (assignedColumn b) (y ∘ Sum.inl)) ∧
      (ProgramSchemas.epoch S start w base T).schema.Image (y ∘ Sum.inr) (a.rows.flatten.site.trans Fin.valEmbedding)
        (fun v => (p v).program) := by
  have h := C.tape_pack_read base header leaf wr hm seeds number B f input seed initial small room hook
    basePorts baseCap startRead T le_rfl q
  exact ⟨h.widths.geometry,h.widths.covers,h.tape⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedRead
section
/-! # Exact signed terminal readback from the augmented public seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds

/-- Every real choice of the nested processor history returns the terminal
geometry and both site widths, and every saved site has its exact ordered
immutable records in the same numbered terminal packet. -/
theorem frozen_terminal_read (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let a := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    (y ∘ Sum.inl) ∘ Sum.inl = a.words ∧
      (∀ b, Covers a.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (assignedColumn b) (y ∘ Sum.inl)) ∧
      (ProgramSchemas.epoch S (d+1) w fmt T).schema.Image (y ∘ Sum.inr)
        (a.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  have widths := plan.frozenLeaf_ports G order position table x
  have b := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity)
  have small := (Nat.le_mul_of_pos_left mass pos).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have read := (plan.frozenStart_reads G order position σ (small.trans_lt room) W tag sites edges ports table x).2
  exact (compiled).terminal_tape_read fmt header key wr hm seeds number mass source x seed₀ old₀ widths.1 room hook
    widths.2 b ⟨read.1,read.2⟩ q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenProfilePins
section
/-! # All saved terminal pins on the genuine selected profile of the frozen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose

/-- Geometry, the two true private extents (including every zero hole),
and the full chronological tape are on the three zero-gate selections of
one augmented output at the original native profile. -/
theorem frozen_profile_pins (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let s := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    let raw := ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
    let input := Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x raw
    (Retained.Terminal.route epochFormat).eval input = s.words ∧
      (∀ b, Covers s.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (Retained.Terminal.width epochFormat b) input) ∧
      (epochFormat).schema.Image ((Retained.Terminal.history epochFormat).eval input)
        (s.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  intro s p raw input
  let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
  have original := plan.frozen_terminal_read G order position W tag sites edges ports table x wr hm seeds number room hook q
  have code := (compiled).machine.nativeCode_readProfile seed₀ base x rfl widths ord fit q
  have views := Retained.Terminal.read epochFormat aug (broadcastOrder (fan S) widths ord T) fit x raw
  have rawEq : readProfile (broadcastOrder (fan S) widths ord T) fit raw = (compiled).machine.packBits seed₀ T le_rfl q := code
  rw [rawEq] at views
  refine ⟨views.1.trans original.1,fun b => ?_,views.2.2.symm ▸ original.2.2⟩
  have sets := original.2.1 b
  have selected : (Retained.Terminal.width epochFormat b).eval input = (assignedColumn b).eval (y ∘ Sum.inl) := by
    refine (views.2.1 b).trans (funext fun z => ?_)
    exact (Frame.initial_eval (fun z => Sum.inr (z.1,b,z.2)) (y ∘ Sum.inl) z).symm
  exact ⟨fun i => by rw [selected]; exact sets.live i, fun i hi => by rw [selected]; exact sets.hole i hi⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSignedPacketGeometry
section
/-! # The actual signed, sewn terminal packet source on the selected frozen profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal
open Packing.Inherited FrozenTape VPVNP.VerifierNetwork
variable {X Geo : Type} [Fintype X] [Fintype Geo] {sites w d res : ℕ}
    (S : Format) (x : ((X ⊕ Fin res) ⊕ S.Output Geo sites w d) → Bool)
private theorem saved_history_read (z : Pins S.Rows S.Payload d) : (saved S).eval x (.inr z) = (history S).eval x z := by
  simp [saved,history]
private theorem saved_width_read (v : Fin sites) (b : Bool) (j : Fin w) :
    (saved S).eval x (.inl (.inr (v,b,j))) = (width S b).eval x (v,j) := by
  simp [saved,width]
end PackedHistoryCircuit.Retained.Terminal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


private theorem merged_mask {az ay : Type} [Fintype az] [Fintype ay] {old : ℕ} {Edge : Type}
    (p : FieldExport.Params) (hp : p.Valid) (edge : Edge ↪ Fin old) (occupied : Fin old → az)
    (f : Frame ay az) (y : ay → Bool)
    (live : ∀ i, (withSewnFields f).eval y (.inl (occupied i))=true ↔ i ∈ Set.range edge)
    (i : Fin (old+p.slots)) :
    (withSewnFields f).eval y (FinalTies.sewnPresent p occupied i) = true ↔ i ∈ Set.range (mergedEdges p hp edge) := by
  apply FinalTies.sewn_present p hp edge occupied f y
  intro j
  simpa only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inl] using live j

private theorem castGroupPort_val {a a' : ℕ} (h : a=a') (j : ℕ)
    (v : Fin ((fan S)^j) × Fin a) :
    (finProdFinEquiv v).val = (Flat.portRows j (privatePorts S (finCongr h).toEmbedding j) v).val := by
  subst a'
  exact (fieldIncomingPorts_val S a j v).symm

variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Fused.W0109p1

include pw room hook in
/-- With the frozen native code for this history, the actual signed terminal
provides the post-sewing program tape, all its field addresses, and the
true occupied cable and port masks on the same staged output. -/
theorem frozen_signed_packet_geometry :
    (scp).Image ((hist₁).eval (Sum.elim ((source₂).eval input₁) saved₁))
        ((s₁).rows.site.trans Fin.valEmbedding) (fun v => (rawState v).program) ∧
    CellAddressPhysical.Represents finalN cells₁ (fun v => (rawState v).program.size)
      (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) ∧
    (∀ i, (source₂).eval input₁ (oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)) = true ↔
      i ∈ Set.range edge₁) ∧ ∀ i, true = true ↔ i ∈ Set.range port₁ := by
  have room₂ : 2*(S.publicProgramFactor^T*mass)<2^w := by omega
  have pins := plan.frozen_profile_pins G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit room₂ hook q
  have pin := (pins.2.1 true)
  have row := (Boundary.seedState_rows S G d order position copies table geom).1
  have bounds := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have geo := compiled_terminalFieldReads actual axes d (compiled) seed₀ row key seeds number mass old₀ room
    bounds count cellNumber vf cf hg short pw q route₁ ext₁ input₁ pins.1 pin
  have capPort : ((fan S)^T)*tiles = portCapacity S V T := by
    rw [seedPortCount (D:=D) d]
    simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using (path_count (np:=V) S T 0).symm
  have one : 1 < 2^w := by
    have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
    exact (show 1 ≤ copies*g₁ from Nat.mul_pos copiesPos hg).trans_lt pw
  have earlier : (fun z => saved₁ (.inr z)) = (Retained.Terminal.history epochFormat).eval input₁ := by
    exact funext (Retained.Terminal.saved_history_read epochFormat input₁)
  have savedWidth (i : Fin (boundaryShape S (d+1) T).sites) (b : Bool) (j : Fin w) :
      saved₁ (.inl (.inr (i,b,j))) = (Retained.Terminal.width epochFormat b).eval input₁ (i,j) :=
    Retained.Terminal.saved_width_read epochFormat input₁ i b j
  have idEq : (((s₁).rows.site.trans (F₀).sites).trans Fin.valEmbedding) = (s₁).rows.site.trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  have image := Grid.staged_terminal_joint_image actual Fintype.card_pos count N₀ h₁ hg short F₀ (attachedName offs copies)
    FinalTies.routePresent epochFormat (s₁).rows.site (s₁).rows.edge oldPort prior₁ source₁ input₁ saved₁ geo.2.zero capPort
    (castGroupPort_val (S:=S) (seedPortCount (D:=D) d) T) geo.2.before geo.2.after geo.2.occupied (by rw [earlier,idEq]; exact pins.2.2)
    (fun v b => (congrArg ParseBatchSort.value (funext (savedWidth ((s₁).rows.site v) b))).trans ((pins.2.1 b).live v)) geo.2.stagedRoom one
  rw [idEq] at image
  refine ⟨image,?_,?_,FinalTies.grouped_port_present p₁⟩
  · let runs := fun v => intervals ((sewnRead N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
      (s₁).rows.edge oldPort edge₁ port₁ v) ∘ Fin.cast (prior₁ v).size)
    have after := staged_represents F₁ source₁ finalN (s₁).rows.site edge₁ port₁ cells₁ (fun v => (prior₁ v).program)
      runs input₁ geo.1 geo.2.stagedRoom
    have zero := staged_constant F₁ source₁ input₁ false
    exact widened_represents (stagedFields F₁) finalN cells₁ _ (s₁).rows.site edge₁ port₁ extend (.inr false)
      ((source₂).eval input₁) (zero.trans geo.2.zero) after
  · intro i
    rw [staged_old]
    exact merged_mask p₁ hp₁ (s₁).rows.edge FinalTies.routePresent
      (boundFrame (factorEnum D) cellNumber cf route₁ ext₁) input₁ geo.2.occupied i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenDirectoryPublication
section
/-! # Native cell placement on the attained frozen grid and the actual free directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- Install the cell and cable rectangles of the selected frozen geometry in
the arena before computing any of its absolute addresses. -/
def Layout.withNetwork (task : Layout) (cells cables : ℕ) : Layout :=
  {task with cube := {task.cube with cells := cells, cables := cables}}

/-- A hardware layout already assigned its correct rectangles is recovered verbatim. -/
theorem Layout.withNetwork_self (task : Layout) : task.withNetwork task.cube.cells task.cube.cables = task := rfl

end RoutingISA.SignedTaskArena

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.CompactMachine RoutingISA.Evaluator
open ProcessorSlots Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical CellMacro.Generator Diagonal DiagonalResidueRAM

variable (template : SignedTaskArena.Layout) (desc : ℕ)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation3 (prettyPrint := false) "task₁" => template.withNetwork cells ((H₁).edges+(p₁).slots)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory R r (actual.program.length+rTime) ell tiles g₁ J₁ desc
local notation3 (prettyPrint := false) "hosts₁" => originalDescriptionRows plan.compiled.machine seed₀ q dir₁ rfl order
local notation3 (prettyPrint := false) "live₁" => Function.Embedding.refl (Fin (R+1) × Fin tiles)
variable {pinCount hTime hInner hw : ℕ} {hwEdge : Type} {gen : Fragment CellMacro.Generator.IO}
    {native : Wiring R r hTime pinCount ell hInner n hwEdge} {pubs : Fin (R+1) → Arg → Word hw}
    {registers : Fin (R+1) → RoutingISA.Bank hw} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin pinCount → Bool} {wire : Exterior R r ell → Bool} {u : Fin (R+1)}
    (node : BootedPinStart gen native pubs registers args pin wire u)
local notation3 (prettyPrint := false) "lib" => install gen n (TeamSiteEvents.macros («w»:=hw) (siteLibrary gen) (nativeClock n))
local notation3 (prettyPrint := false) "f₀" => native.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "L₀" => native.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "fs₀" => native.processorFields u pin wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory fs₀ hw

variable (a : StartupArena) (ua : Fin a.teams) (slot : ℕ) (packet : ReferencePacket hw pinCount) (headerBits : List Bool)
    (pf : Pins.ProcessorFields (a.operands ua slot packet).layout) (advice : AdviceLayout)
    (other : Arg → Word hw) (old : Fin 81 → Word hw)
    (origin gap bufferExtent raw team subtotalWidth fresh reserve₀ gates outputs width off stripe : ℕ)
    (guess : Fin (native.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
local notation3 (prettyPrint := false) "B" => a.operands ua slot packet
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (task₁).cube.cables cells J₁ desc gap
local notation3 (prettyPrint := false) "tabs" => bases origin (task₁).cube.cables cells J₁
local notation3 (prettyPrint := false) "controlBase" => controlsBase origin (task₁).cube.cables cells J₁ ((R+1)*tiles)

set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

include pw room hook in
/-- The original frozen row order and the complete emitted cell table
drive the placement of this booted pin's physical free directory. -/
theorem frozen_profile_publication {o clock : ℕ} {words : Fin o → ℕ}
    (sitePos : 0<(H₁).sites)
    (wireFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c<2^packetWidth)
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth (pubs u) lib (registers u) initial True clock origin words
      (BootResidence (F:=pf) a ua slot packet f₀ advice (pubs u) lib headerBits initial (registers u)))
    (rows : ∀ ret : Returns (withStartup pinGeometry) (pubs u) lib (registers u) initial,
      Image F₂ (@TerminalCells.originalPins ((fan S)^T) tiles (H₁).sites sitePos offs) id ((source₂).eval input₁)
        origin (readings ret.val.2.2) ∧ ∀ i : Fin 37,readings ret.val.2.2 (controlBase+i.val)=(task₁).controls i.val)
    (pubEq : pubs u=(B).bank (core (withDemandBase ((task₁).routeBank a.frame other) a.next) origin (task₁).cube.cables cells))
    (installed : packet.extension=signedProfileExtension task₁ old dir₁ origin (task₁).cube.cables cells
      raw team subtotalWidth fresh reserve₀ gates outputs width off stripe)
    (fits₀ : (B).Fits hw) (room₀ : (task₁).cube.stop<2^hw) (one : 1<2^hw) (hk : k≤packetWidth)
    (wide : packetWidth≤hw) (cellPos : 0<cells) (cellFit : cells≤2^hw)
    (span : a.next+7*(dir₁).candidates≤origin) (rawRoom : a.next+7*(dir₁).candidates≤(task₁).cube.header.header)
    (ta : R+1=a.teams) (ra : r=a.processors) (la : actual.program.length+rTime=a.literal) (ea : ell=a.link)
    (rs : r≤tiles) (posR : 0<r) (positiveTail : 0<(actual.program.length+rTime)/2)
    (tail : J₁*desc≤(R+1)*r*((actual.program.length+rTime)/2))
    (localRoom : ∀ c,suppliedSize finalN cells₁ c+gap+(∑ j,if cells₁ (hosts₁ j)=c then desc else 0)≤(task₁).cube.cellStride)
    (globalRoom : ∀ c,suppliedSize finalN cells₁ c+gap+J₁*desc≤bufferExtent)
    (ctl : controlBase+8<2^hw)
    (wrRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir₁ (loc).raw (tabs).livePairs bufferExtent)<2^hw)
    (dst : (f₀).dst=a.broadcastBase) (length : headerBits.length=a.header) (gap₀ : (task₁).controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) (pubs u) lib (registers u) initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤clock ∧
      BootResidence (F:=pf) a ua slot packet f₀ advice (pubs u) lib headerBits initial (registers u) guess ret.val.2.2 ∧
      (∀ i : Fin 37,readings ret.val.2.2 (controlBase+i.val)=(task₁).controls i.val) ∧
      PublishedPin task₁ dir₁ finalN cells₁ edge₁ port₁ hosts₁ live₁ a ua slot packet origin gap f₀ headerBits pf
        (pubs u) lib guess (node.pins guess).val.2.1 (node.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (node.used+traceCost (node.pins guess).val.1) (traceCost ret.val.1) := by
  have net := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have bounds : (dir₁).DestinationBounds := by
    refine ⟨positiveTail,hg,posR,le_rfl,?_⟩
    simpa only [freeDirectory,Directory.Layout.stride,Nat.add_sub_cancel,publicWidth] using
      gridRoom actual (show 0<tiles from Fintype.card_pos)
  have epochsFit : (fan S)^T≤R+1 := by
    rw [←count]
    apply Nat.le_mul_of_pos_right
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at count
    omega
  obtain ⟨ret,spelling,cost,resident,_,published⟩ := booted_profile_publication task₁ dir₁ finalN cells₁ edge₁ port₁ hosts₁ live₁ a ua slot packet origin gap
    headerBits pf node (fun v => (rawState v).program.size) (s₁).rows.site F₂ ((source₂).eval input₁)
    net (fun _ => rfl) wireFit (fun _ => rfl) other old bufferExtent raw team subtotalWidth fresh reserve₀ gates outputs
    width off stripe advice guess paths (fun ret => ⟨plan.frozen_routing_image G order position W tag sites edges
      ports table x q dir₁ sitePos F₂ ((source₂).eval input₁) origin (readings ret.val.2.2) (rows ret).1,fun i : Fin 28 => (rows ret).2 (i.castLE (by decide))⟩)
    pubEq installed fits₀ room₀ one hk wide cellPos cellFit span rawRoom ta ra la ea (by decide : 0<2) le_rfl
    (Nat.succ_pos R) rs (Nat.mul_le_mul_right tiles epochsFit) tail bounds localRoom globalRoom ctl wrRoom dst length gap₀
  exact ⟨ret,spelling,cost,resident,(rows ret).2,published⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenEnrichedPacketGeometry
section
/-! # The issued signed field representation on the enriched terminal network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁

/-- The issued field and its actual evaluated operand on this terminal history. -/
noncomputable abbrev frozenIssuedReportGeometry := (F₂,(source₂).eval input₁)

local notation3 (prettyPrint := false) "attachedProgram[" h "]" => sewnPrograms N₀ lane₁ (h).bundle
  (fun _ : FreeBlock R tiles => g₁) (freeLane hg (gridRoom actual Fintype.card_pos)) (h).groupOwner
    ((h).groupAligned hg (gridRoom actual Fintype.card_pos)) (s₁).rows.edge oldPort edge₁ port₁ prior₁

include pw room hook in
/-- The reached signed field names the actual enriched sites, cables, grouped
ports, and private widths. Equality of the two host assignments transports
the already evaluated field; all registers and inputs stay on the same q. -/
theorem frozen_issued_enriched_rep
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    Packing.CellAddressPhysical.Represents N cells₁ (fun v => (ps v).program.size) (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) := by
  intro N ps
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach = retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  have rep := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm
    seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  change Packing.CellAddressPhysical.Represents (finalLayout p₁ attach) cells₁ (fun v => ((attachedProgram[attach]) v).program.size)
    (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) at rep
  rw [same] at rep
  exact rep

/-- The emitted cell's private dimension is exactly the original enriched
network's dimension. Both the network and all site program sizes are
transported along the equality of the two host assignments for this history. -/
theorem frozen_enriched_externalBase
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) (c : Fin cells) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    Packing.CellAddresses.externalBase (finalLayout p₁ h₁) cells₁ c (fun v => ((attachedProgram[h₁]) v).program.size) =
      Packing.CellAddresses.externalBase N cells₁ c (fun v => (ps v).program.size) := by
  intro N ps
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach=retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  change Packing.CellAddresses.externalBase (finalLayout p₁ attach) cells₁ c (fun v => ((attachedProgram[attach]) v).program.size) =
    Packing.CellAddresses.externalBase (finalLayout p₁ retained) cells₁ c (fun v => ((attachedProgram[retained]) v).program.size)
  rw [same]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOriginalCellOwner
section
/-! # Original delivery keys in the signed native packet's real cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet CellSparse.Packet.Source Packing.Inherited FrozenTape SiteWords LiveWords

/-- The opaque keys of an arbitrary native directory with the mixed scheduled roster
are exactly the entries at the corresponding real cell. Public paid-factor boxes
may occur on all other anchor rows. -/
theorem directory_original_owner {a C cap d t J : ℕ} {R B U V E : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box (Fin J)))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C)
    (off box : Fin a → ℕ) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
    (rosterEq : boxes = originalBoxes entry known) (c : Fin C) (j : Fin J) :
    Sum.inr j ∈ (directory S L boxes sh lh priv rep args x y cells off box).cellBoxes c.castSucc ↔
      cells (entry j) = c := by
  subst boxes
  rw [← originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j,
    List.mem_filterMap]
  constructor
  · intro h
    exact ⟨.inr j,h,rfl⟩
  · rintro ⟨b,h,read⟩
    cases b with
    | inl _ => cases read
    | inr b => cases read; exact h

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire from OAI.Fused.W0109p1
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

/-- The mixed scheduled roster and its decoded host cells on the actual frozen word. -/
abbrev FrozenOriginalInputs : Prop :=
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j)

/-- All original-box memberships in the real published native directory. -/
abbrev FrozenOriginalReceivers : Prop :=
    ∀ c : Fin cells, ∀ j : Fin J₁, Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c

include seeds count hg short pw room hook in
/-- The actual frozen word implements both inputs to the private-box receiver.
Its mixed roster uses the true retained-site embedding, and the terminal field
decodes each embedded row at the geometric cell used by the signed bank. -/
theorem frozen_prepared_original_inputs :
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j) := by
  refine ⟨scheduledBoxes_eq publicDir plan.compiled seed₀ rfl order (fun _ => rfl)
    (Boundary.seedState_rows S G d order position copies table geom).1 q number sitePos,?_⟩
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  intro j
  exact TerminalTable.cell_live F₂ finalN cells₁ (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program)
    cellPos physical (original j)

include seeds pw room hook in
/-- On the native word for this history, the prepared directory places the key of
each original private description in precisely the cell of its actual retained site. -/
theorem frozen_prepared_original_receiver (c : Fin cells) (j : Fin J₁) :
    Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c := by
  have inputs := plan.frozen_prepared_original_inputs G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos
  have mem := directory_original_owner scp final₁ boxes₁ hs hf priv₁ reports₁ args₁
    ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ entry₁ known₁ inputs.1 c j
  exact mem.trans (congrArg (· = c) (inputs.2 j)).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOriginalIssuedDirectory
section
/-! # The emitted directory as a directory of the original sources -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire from OAI.Fused.W0109p1
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

local notation3 (prettyPrint := false) "originalDir" => directory scp final₁ (originalBoxes entry₁ known₁) hs hf
  priv₁ reports₁ args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

/-- The decoder's original input anchors and the public scheduling table give
the same mixed box array. All remaining directory fields are read from the
one returned word, including its box offsets. -/
noncomputable def originalIssuedDirectory
    (originals : boxes₁ = originalBoxes entry₁ known₁) :
    {normalized : SiteWords.Directory (Fin (roster (H₁).sites scp final₁).length) (Fin J₁) (cells+1) //
      directory₁=normalized} :=
  ⟨originalDir,congrArg (fun boxes => directory scp final₁ boxes hs hf priv₁ reports₁ args₁
    ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁) originals⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
