-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0105
import OAI.Fused.W0084
import OAI.Fused.W0046
import OAI.Fused.W0101
import OAI.Fused.W0098
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Fused.B0357
import OAI.Fused.B0294x2
import OAI.Fused.B0324
import OAI.Fused.B0249x1
import OAI.Computability.BorderVNP.TransmissionJointReads
import OAI.Fused.B0326

-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterBirthInputs
section
/-! # Original physical birth lanes through the attained enriched outer history

At each tracked power slot, its private program and its mathematical selected
table pull the very same incidence words back through the entire replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Diagonal.CellEntries Diagonal.CellEntries.EnrichedOuterReplay
open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
open private move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

universe u
variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- Enumerate the tracked team labels in the same nested order as the replay. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {width : ℕ → ℕ}
    (M : Epoch.{u} deep ht good V width) (rows : M.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : M.FieldRows rows oldPort nextPort) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := t)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team t) Param Gadget exp (c i).val.pack.layout)

include fieldRows in
/-- Every saved birth input lane at the selected power slot is the lane
read by the same retained child program before this epoch. -/
theorem privatePrograms_birthInput (q : (M.choice c).Index) (w : PowerSlot (Port (fan S) Team (t+1)) Param exp)
    (x : PowerInput ((M.choice c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P t) := portFintype
    let : Fintype (Port (fan S) P (t+1)) := portFintype
    let v := (emit M y hy pos c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.choice c).term q).val.pack.layout ((M.choice c).term q).val.rows.edge nextPort
      v (M.privatePrograms rows c old number q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (emitPowerInput y hy pos M c tag q w x) := by
  let : Fintype (Port (fan S) P t) := portFintype
  let : Fintype (Port (fan S) P (t+1)) := portFintype
  let run := M.run c
  let init := M.installedPrivatePrograms rows c old
  let input := fun i => EnrichedSiteReplay.installed run i (tag i)
  let final := ((M.choice c).term q).val.pack.layout
  let v := (emit M y hy pos c tag q).words.site w
  let v' := (tag w.1.1).words.site (w.1.2,w.2)
  let edge := fieldRows.layout.edges S.rounds (run.root q)
  let port := Flat.portRows S.rounds (rows.ports S.rounds)
  let progs := M.privatePrograms rows c old number q
  let f₁ := portFintype (k := fan S) (P := P) (b := t+1)
  let f₀ := instFintypeProd (Fin (fan S)) (Port (fan S) P t)
  let flatProgs := M.F.flatPrivatePrograms M.saveNames rows number run.flat init q
  have atFinal := birthInput_numbered final edge nextPort v (progs v) _ fieldRows.outputCap (fieldRows.outputRows c q) x
  have atPorts := birthInput_portNumbered final edge port progs nextPort fieldRows.outputPortCap fieldRows.outputPorts v x
  have changed := birthInput_instance f₀ f₁ final edge port flatProgs v x
  let before := DenseReplay.flatPowerInput M.F y hy pos (EnrichedSiteReplay.storage M.saveNames) run.flat input q w x
  have hi := M.installedPrivatePrograms_birthInput rows oldPort nextPort fieldRows c old w.1.1 v' before
  have hs := installed_power_site M c tag w.1.1 (w.1.2,w.2)
  have atInit : birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1)) (rows.ports 0)
      ((input w.1.1).words.site (w.1.2,w.2)) (init w.1.1 _) before =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge oldPort v' (old w.1.1 v')
        (EnrichedSiteReplay.installedPowerInput run w.1.1 v' before) :=
    (congrArg (fun s => birthInput (M.view 0 (run.flat w.1.1)).pack.layout (fieldRows.layout.edges 0 (run.flat w.1.1))
      (rows.ports 0) s (init w.1.1 s) before) hs).trans hi
  have pulled := M.F.flatPrivatePrograms_birthInput M.saveNames rows fieldRows.layout number y hy pos run.flat init input q w x
  exact (atFinal.trans (atPorts.trans changed)).trans (pulled.trans atInit)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {width : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V width) (rows : ∀ n hn, (M n hn).F.SiteRows)
    {cap : ℕ → ℕ} (ports : ∀ n, Port (fan S) P n ↪ Fin (cap n))
    (fieldRows : ∀ n hn, (M n hn).FieldRows (rows n hn) (ports n) (ports (n+1)))
    (number : e.Entry → ℕ)

private abbrev geometry (n : ℕ) (a : Admissible good n) := a.val.pack.layout

include fieldRows in
/-- The physical birth input at a power slot after the actual indexed outer step. -/
theorem stepPrivatePrograms_birthInput (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := n)) _ (c j).val.pack.layout)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (q : (M.epoch n c).Index) (w : PowerSlot (Port (fan S) Team (n+1)) Param exp)
    (x : PowerInput ((M.epoch n c).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let : Fintype (Port (fan S) P (n+1)) := portFintype
    let v := (advance M y hy pos n c tag q).words.site w
    let v' := (tag w.1.1).words.site (w.1.2,w.2)
    birthInput ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      v (M.stepPrivatePrograms rows number hn c old q v) x =
      birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge (ports n) v' (old w.1.1 v')
        (advancePowerInput y hy pos M n hn c tag w q x) := by
  let : Fintype (Port (fan S) P n) := portFintype
  let : Fintype (Port (fan S) P (n+1)) := portFintype
  let state := fun a : Admissible good (n+1) => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout
  let env := fun a : Admissible good (n+1) => PowerInput a.val.pack.layout → PowerInput (c w.1.1).val.pack.layout
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let value (a : Admissible good (n+1)) (t : state a) (p : Site.Programs a.val.pack.layout) (x' : PowerInput a.val.pack.layout) :=
    birthInput a.val.pack.layout a.val.rows.edge (ports (n+1)) (t.words.site w) (p _) x'
  let prior (x' : PowerInput (c w.1.1).val.pack.layout) := birthInput (c w.1.1).val.pack.layout (c w.1.1).val.rows.edge
    (ports n) ((tag w.1.1).words.site (w.1.2,w.2)) (old w.1.1 _) x'
  have carry {z z' : ProfileSum (Admissible good (n+1))} (he : z=z') (f : ∀ j, state (z'.term j))
      (g : ∀ j, env (z'.term j)) (p : family z') (ok : ∀ j x', value _ (f j) (p j) x' = prior (g j x')) :
      ∀ j x', value _ (move (V := state) he.symm f j) (Eq.mpr (congrArg family he) p j) x' =
        prior (move (V := env) he.symm g j x') := by
    subst z'
    exact ok
  unfold advance
  rw [dite_eq_left hn]
  exact carry (dite_eq_left hn) (emit (M n hn) y hy pos c tag)
    (fun j => emitPowerInput y hy pos (M n hn) c tag j w) ((M n hn).privatePrograms (rows n hn) c old number)
    (fun j => (M n hn).privatePrograms_birthInput y hy pos (rows n hn) (ports n) (ports (n+1)) (fieldRows n hn) number c old tag j w) q x

variable {Hidden : Type} (bottom : Admissible good 0)
    (base : @Site.Programs D _ (portFintype (k := fan S) (P := P) (b := 0)) _ bottom.val.pack.layout)
    (seed : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

include fieldRows in
/-- All original birth lanes agree on the actual retained owner and row-major
leaf through the complete selected outer history. -/
theorem historyPrivatePrograms_birthInput (n : ℕ) (hn : n≤T) (z : Fin ((fan S)^n) → Hidden)
    (q : (packHistory bottom M.epoch n).Index) (w : PowerSlot (Port (fan S) Team n) Param exp)
    (x : PowerInput ((packHistory bottom M.epoch n).term q).val.pack.layout) :
    let : Fintype (Port (fan S) P n) := portFintype
    let a := (packHistory bottom M.epoch n).term q
    let v := (Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n z q).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team n w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput a.val.pack.layout a.val.rows.edge (ports n) v (M.historyPrivatePrograms rows number bottom base n hn q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed n hn z q w x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let sub := fun j : Fin (fan S) => fun i => z (copyIndex (fan S) n (j,i))
    let tag := fun j => Outer.term (geometry (good := good)) bottom M.epoch seed (advance M y hy pos) n (sub j) (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n h.le (q.1 j)
    exact (M.stepPrivatePrograms_birthInput y hy pos rows ports fieldRows number n h c old tag q.2 w x).trans
      (ih h.le (sub w.1.1) (q.1 w.1.1) (w.1.2,w.2) _)

include fieldRows in
/-- In the flattened outer directory each retained native birth lane equals its
original input lane on the reconstructed original leaf. -/
theorem terminalPrivatePrograms_birthInput (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (w : PowerSlot (Port (fan S) Team T) Param exp)
    (x : PowerInput (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout) :
    let : Fintype (Port (fan S) P T) := portFintype
    let a := (packHistory bottom M.epoch T).term q
    let v := (terminal M y hy pos bottom seed q z).words.site w
    let : Fintype (Port (fan S) P 0) := portFintype
    let idx := portEquiv (fan S) Team T w.1
    let old := (seed (z idx.1)).words.site (idx.2,w.2)
    birthInput (flattenPack T a.val.pack).layout a.val.rows.edge (Flat.portRows T (ports T))
      v (M.terminalPrivatePrograms rows number bottom base q v) x =
      birthInput bottom.val.pack.layout bottom.val.rows.edge (ports 0) old (base old)
        (historyPowerInput y hy pos M bottom seed T le_rfl z q w ⟨x.edges,nestedPorts bits (fan S) T x.ports⟩) := by
  let : Fintype (Port (fan S) P T) := portFintype
  let a := (packHistory bottom M.epoch T).term q
  let v := (terminal M y hy pos bottom seed q z).words.site w
  exact (birthInput_flat T a.val.pack a.val.rows.edge (ports T) v
    (M.historyPrivatePrograms rows number bottom base T le_rfl q v) x).trans
    (M.historyPrivatePrograms_birthInput y hy pos rows ports fieldRows number bottom base seed T le_rfl z q w _)

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeStartupWorkspace
section
/-! # The selected cube's public workspace before routing the actual descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena
open TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ}

/-- The complete common prefix alone fits a rounded physical link before any
route table or private payload is formed. -/
theorem JointSchedule.eventually_startup_header {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      ∀ len : ℕ, (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → len ≤ r*b.physical.link n := by
  have pos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fit := Routing.eventually_fit_block (α := s.α) (ξ := (s.τ:ℝ)/5) (by positivity)
    (by linarith only [s.tau_small,s.alpha_small])
  filter_upwards [b.eventually_lengths 0,fit,eventually_ge_atTop 1] with n lengths small hn
  intro r len header
  let R := b.physical.teamsPred n+1
  have hR : 2 < R := lengths.teams.1
  let zero : Fin R → Fin R → ℕ := fun _ _ => 0
  let team : Fin R := ⟨0,by omega⟩
  have bound := small r R len hR (stretch_one ..) lengths.teams.2 header zero
    (fun u => by simp [Routing.demand,zero]) team team
  have eq : b.physical.link n = TeamScales.link ((s.τ:ℝ)/5) R n := by
    dsimp only [R]
    rw [(b.sizes hn).1]
    rfl
  rw [eq]
  omega

set_option maxRecDepth 4000 in
/-- The startup arena, true seven-word demand reservation, compiled geometry
scratch, and selected cube arena fit at one threshold. Only the physical slot
and geometry-packet inputs enter the estimate. The budget precedes every
actual geometry output or data placement. -/
theorem JointSchedule.eventually_cube_startup_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := R*exterior ξ r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (len copied slots profile gates outputs width : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0 < slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams = R → dir.processors = r → dir.entries = (epochCopies S)^T*V →
        dir.fields ≤ 2 → dir.block = blockWidth slots V → dir.literal = literal s.α n → 1 ≤ width →
        GeometryAdviceRate.packetWords gates profile outputs width*w ≤ r*TeamScales.width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        initial.frame+112 ≤ initial.next ∧ base ≤ 2*r*n ∧ 0 < arena.header.d ∧ 0 < arena.header.blocks ∧
          1000000 < 2^w ∧ 1000000*X < 2^w ∧ arena.stop < 2^w ∧
          ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have space := eventually_cover_workspace_fields (Epoch.Cube D) ha s.alpha_small ht s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_startup_header,b.eventually_selected_cube_workspace cube,space,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n headerRoom cubeRoom cover word hn
  intro r R w ξ X symbols start V T cells cables dir len copied slots profile gates outputs width lenFit
    copiedFit slotsPos slotsLo slotsHi nt nr ne nf nb nl widthPos charged initial base sizes arena
  have hr := stretch_one b.ρ n
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (epochCopies S) n at count
  have hl : b.physical.link n = TeamScales.link ξ R n := by rw [count]; rfl
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have blockExp : 0 ≤ 1-ξ/3 := by dsimp only [ξ]; linarith only [s.tau_small,s.alpha_small]
  have blockPos : 1 ≤ block ξ n := Nat.le_floor (by simpa using Real.one_le_rpow one blockExp)
  have positiveW : 1 ≤ w := by
    have wide := word.2.2.1
    change 1*(r*n+1)^1 < 2^w at wide
    by_contra! bad
    rw [show w = 0 by omega,pow_zero,pow_one,one_mul] at wide
    omega
  let actual : StartupArena := ⟨TeamScales.teams s.α s.τ (epochCopies S) n,r,literal s.α n,
    TeamScales.link ξ (TeamScales.teams s.α s.τ (epochCopies S) n) n,len,copied⟩
  have identical : initial = actual := by dsimp only [initial,actual]; rw [hl,count]
  have enough : len ≤ r*actual.link := by simpa only [actual,← count,← hl] using headerRoom len lenFit
  have support := cover r len copied w slots profile gates outputs width dir hr slotsPos slotsLo slotsHi
    (nt.trans count) nr ne nf nb nl enough (copiedFit.trans (Nat.le_mul_of_pos_right _ blockPos)) word.1
    widthPos positiveW charged
  change actual.frame+112 ≤ actual.next ∧ GeometryAdvice.Allocation.stop (actual.next+7*dir.candidates)
    profile gates outputs width w ≤ 2*r*n ∧ _ at support
  rw [← identical] at support
  exact ⟨support.1,support.2.1,cubeRoom dir initial.next profile gates outputs width support.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubePublicationRoom
section
/-! # Actual optimizer scores and compact directory words at the joint schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single selected logarithmic-power word pays the address field width
and the full squared logarithm of the native label arithmetic. -/
theorem JointSchedule.eventually_directory_word (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let L := logWidth (stretch b.ρ n) n
      16*(L+2) ≤ b.physical.word n ∧ L^2 ≤ b.physical.word n := by
  filter_upwards [eventually_ge_atTop (2^32),eventually_ge_atTop 1] with n large hn
  intro L
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have lo : 32 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r,
      ← Nat.clog_pow 2 32 (by decide)]
    exact Nat.clog_mono_right _ (large.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have lower : 16*(L+2) ≤ L^2 := by
    have k := Nat.mul_le_mul_right L lo
    rw [pow_two]
    omega
  have square : L^2 ≤ b.physical.word n :=
    Nat.pow_le_pow_right (by omega : 0 < L) (by omega : 2 ≤ (E+1)+1)
  exact ⟨lower.trans square,square⟩

/-- The true initial cover supplies at least one tile per processor, while
the number of inherited bundles never exceeds the physical team count. -/
theorem JointSchedule.eventually_directory_cover (b : JointSchedule.{u} s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      r ≤ V ∧ V ≤ r*n ∧ (epochCopies S)^(epochs s.τ n) ≤ b.physical.teamsPred n+1 := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ) < 9/10)
    (CoverScale.factor (Epoch.Cube D)),eventually_ge_atTop 1] with n length cut hn
  intro r V
  rw [Real.rpow_zero,mul_one] at cut
  have fpos : (0:ℝ) < CoverScale.factor (Epoch.Cube D) := by
    exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor (Epoch.Cube D))
  have low : (r:ℝ) ≤ V := ((le_div_iff₀ fpos).mpr (mul_le_mul_of_nonneg_left cut (by positivity))).trans
    length.cover.2.2.1.le
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have high := length.cover.2.2.2.1.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Nat.cast_nonneg r))
  have copies : 1 ≤ TeamScales.width n s.α := by
    have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
    apply Nat.le_floor
    simpa using Real.one_le_rpow one αpos.le
  refine ⟨by exact_mod_cast low,by exact_mod_cast high,?_⟩
  rw [(b.sizes hn).1]
  exact Nat.le_mul_of_pos_left _ copies

/-- The calibrated signed geometry bounds both the concrete packed label score
and every compact seven-word directory field. The size test here is the output
length of the actual geometry exporter. Its address bounds use the real final
cell and cable counts supplied to that exporter. -/
theorem JointSchedule.eventually_cube_publication_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      ∀ (dir : Directory.Layout) (slots wires base profile gates outputs width cables cells gap : ℕ),
        dir.DestinationBounds → dir.teams = R → dir.processors = r → dir.sites = V →
        dir.entries = (epochCopies S)^(epochs s.τ n)*V → dir.literal = literal s.α n →
        dir.link = TeamScales.link ξ R n → dir.block = blockWidth slots V →
        0 < slots → r*dir.literal ≤ slots → slots ≤ r*n → dir.description ≤ dir.literal/2 →
        dir.entries*dir.description ≤ dir.teams*r*(dir.literal/2) → gap ≤ n^2 → wires ≤ 2*R*X →
        let live := dir.teams*dir.sites
        let fresh := base+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs width
        let stop := GeometryAdvice.Allocation.stop fresh profile gates outputs width w
        let table := RoutingOutputs.bases origin cables cells dir.entries
        cables*3+RoutingOutputs.count cables cells dir.entries live+((cells+(dir.entries+cells))+37) ≤ outputs →
        stop ≤ 2*r*n → stop < 2^w →
        Cube.LabelIndex.wordEnvelope (Cube.labelCount s.α (cube.pred+1) n)
          (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w ∧
        fresh ≤ origin ∧ RoutingOutputs.controlsBase origin cables cells dir.entries live+36 < 2^w ∧
        TeamScales.width n (1/5)+gap+dir.entries*dir.description ≤ 3*(r*n)^2 ∧
        Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs (3*(r*n)^2)) < 2^w := by
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have ξpos : 0 ≤ (s.τ:ℝ)/5 := by positivity
  have optimizer := Cube.LabelIndex.eventually_publication_words αpos (cube.pred+1) s.alpha_cube ξpos s.label_slack.1
  filter_upwards [b.eventually_directory_word,b.eventually_directory_cover,b.eventually_cube_primitives cube,
    optimizer,eventually_ge_atTop 1] with n machine cover scaled label hn
  intro r w R ξ X V dir slots wires base profile gates outputs width cables cells gap bound teams proc sites
    entries literalEq linkEq blockEq pos enough short desc tail gapFit wire live fresh origin stop table out stopBound stopFit
  have team : dir.teams ≤ n := teams ▸ scaled.2.2.1
  have actual := label dir w wires bound literalEq team (proc ▸ machine.2) (by simpa only [teams,proc] using wire)
  have bundles : dir.entries ≤ dir.teams*dir.sites := by
    rw [entries,teams,sites]
    exact Nat.mul_le_mul_right _ cover.2.2
  exact ⟨actual.2.2,output_directory_room dir hn (stretch_one ..) αpos.le ξpos team proc bound.fields
    literalEq (teams ▸ linkEq) (sites ▸ cover.1) (sites ▸ cover.2.1) (sites ▸ blockEq) pos enough short
    desc bundles tail gapFit machine.1 out stopBound stopFit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryClock
section
/-! # Native geometry and delivery clocks at the actual selected processor word

The sparse Boolean geometry compiler can use short address fields internally.
Its emitted packet is serialized at the hardware word of the joint schedule.
The logarithmic exponent chosen before the schedule pays for that word
together with the emitter's own polynomial overhead.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube
open private charge_bound from OAI.Fused.B0304a
open private scan_bound from OAI.Fused.B0357

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxRecDepth 5000 in
/-- At the chosen stretched batch, admit the genuine interpreter at any numerical
gate count bounded by the Boolean budget, including a length-only reservation. -/
theorem JointSchedule.eventually_numeric_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {g k reserve o field : ℕ},
        1 ≤ field → k ≤ 4*g →
        ((g+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let bits := packetWords k reserve o field*w
        let work := GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks k reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  let C : ℝ := 3072*(H+1)*2
  let cost : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let coeff : ℝ := 2*C+2*cost
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,eventually_ge_atTop 1,
    eventually_rpow_gap (by norm_num : (925/1000:ℝ)<93/100) (coeff+1),
    eventually_le_rounded_width (by norm_num : (93/100:ℝ)<95/100) (by norm_num : (0:ℝ)<95/100)
      (by norm_num : (0:ℝ)<1) 1] with n length cover hn gap rounded
  intro r w R V J g k reserve o field fieldPos count size bits work
  let L := logWidth r n
  let N := (n:ℝ)^(925/1000:ℝ)
  have hr := stretch_one b.ρ n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have npos := zero_lt_one.trans_le one
  have lpos : 1 ≤ L := (indexWidths hr hn).1
  have lreal : 1 ≤ (L:ℝ) := by exact_mod_cast lpos
  have word : (w:ℝ) ≤ 1*(L:ℝ)^(E+2) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    simp
  have measured := charge_bound (σ := 92/100) (E := E+2) (D := degree) (by norm_num)
    hr hn fieldPos count size word
  rw [show (1:ℝ)+1=2 by norm_num] at measured
  change (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤
    (r:ℝ)*(C*(n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2))) at measured
  have logs : (L:ℝ)^(degree+(E+2)) ≤ (n:ℝ)^((s.τ:ℝ)/2000) :=
    (pow_le_pow_right₀ lreal power).trans length.logs
  have base : (n:ℝ)^(92/100:ℝ)*(L:ℝ)^(degree+(E+2)) ≤ N := calc
    _ ≤ (n:ℝ)^(92/100:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) := by gcongr
    _ = (n:ℝ)^((92/100:ℝ)+(s.τ:ℝ)/2000) := (Real.rpow_add npos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.tau_small,s.alpha_small])
  have geometry : (GeometryAdviceRate.ticks k reserve o field w + bits:ℕ) ≤ (r:ℝ)*(C*N) := by
    apply measured.trans
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base hC) (Nat.cast_nonneg r)
  have jfit : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have rowBound : ((R*V:ℕ):ℝ) ≤ (r:ℝ)*N := calc
    _ ≤ (n:ℝ)^(2*(s.α:ℝ))*(r*(n:ℝ)^(9/10:ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul length.teams.2 length.cover.2.2.2.1 (Nat.cast_nonneg _) (by positivity)
    _ = (r:ℝ)*(n:ℝ)^(2*(s.α:ℝ)+9/10) := by rw [Real.rpow_add npos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [s.alpha_small])) (Nat.cast_nonneg r)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  have nval : 1 ≤ N := Real.one_le_rpow one (by norm_num)
  have rN : 1 ≤ (r:ℝ)*N := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) nval
  have scan : (deliveryScanTicks J R V:ℝ) ≤ 2*cost*((r:ℝ)*N) := calc
    _ ≤ (cost:ℝ)*(((R*V:ℕ):ℝ)+1) := by exact_mod_cast scan_bound J R V jfit
    _ ≤ (cost:ℝ)*(2*((r:ℝ)*N)) := mul_le_mul_of_nonneg_left (by linarith only [rowBound,rN]) (Nat.cast_nonneg cost)
    _ = _ := by ring
  have wpos : 1 ≤ w := Nat.one_le_pow _ _ lpos
  have reserved : reserve ≤ bits := (show reserve ≤ packetWords k reserve o field by unfold packetWords; omega).trans
    (Nat.le_mul_of_pos_right _ wpos)
  have add : (reserve:ℝ) ≤ (r:ℝ)*(C*N) := ((Nat.cast_le (α := ℝ)).mpr
    (reserved.trans (Nat.le_add_left bits (GeometryAdviceRate.ticks k reserve o field w)))).trans geometry
  have all : (work:ℝ) ≤ (r:ℝ)*(coeff*N) := by
    change ((GeometryAdviceRate.ticks k reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ):ℝ) ≤ _
    rw [Nat.cast_add,Nat.cast_add]
    dsimp only [coeff]
    nlinarith only [geometry,add,scan]
  have strict : coeff*N < (n:ℝ)^(93/100:ℝ) := by
    change (coeff+1)*N ≤ _ at gap
    nlinarith only [gap,zero_lt_one.trans_le nval]
  have final := all.trans_lt (mul_lt_mul_of_pos_left strict rpos)
  refine ⟨final,?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact ((Nat.cast_le (α := ℝ)).mpr (show GeometryAdviceRate.ticks k reserve o field w+bits ≤ work by
    dsimp only [work]; omega)).trans (final.le.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using rounded) (Nat.cast_nonneg r)))

set_option maxRecDepth 5000 in
/-- The whole physical packet, its native evaluation, the reserved profile and
both genuine delivery scans fit the 0.93 bound on the already selected batch.
The threshold precedes the query and wire types as well as the sparse frames.
-/
theorem JointSchedule.eventually_geometry_reconstruction_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree : ℕ) (power : degree+(E+2) ≤ dlog)
    (H : ℝ) (nonneg : 0 ≤ H) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let J := (epochCopies S)^(epochs s.τ n)*V
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active reserve o field : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
          H*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        let work := GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V
        (work:ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power H nonneg] with n charge
  intro r w R V J X Y P _ _ _ active reserve o field hist order fit emit x fieldPos size
  exact charge fieldPos (exportRows_size hist order fit emit x) size

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryStripe
section
/-! # Geometry-stripe placement at the selected RAM word on the true processor literal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Packing PackedHistoryCircuit.Normalized
open GeometryAdviceRate TeamContraction TeamContraction.ProcessorSlots VPVNP

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete physical program prefix, the geometry bit stripe and the
original private half-literal occupy disjoint parts of the same processor
word. The charged packet is serialized at the true joint-schedule width.
The result holds for each fixed signed or field-valued hardware program. -/
theorem JointSchedule.eventually_geometry_literal_stripe (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (p : UniversalMachine.Program) (args regs : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      ∀ bits : ℕ, bits ≤ r*width n (95/100:ℝ) →
        entryLiteral p (w+1) n (prefixCapacity r args regs w n+1) < literal s.α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal s.α n/8 ∧
        literal s.α n/4+stripeWidth bits r ≤ literal s.α n-literal s.α n/2 := by
  let C := (UniversalMachine.programPrefix p).length+(args+regs+12)+12+16
  have exponent : 0 < 1-(s.α:ℝ)/3 := by linarith only [s.alpha_small]
  filter_upwards [b.eventually_lengths 0,eventually_ge_atTop 1,
    eventually_le_rounded_width (by linarith only [s.tau_small,s.alpha_small] : (s.τ:ℝ)/2000 < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ) < 1/8) C,
    eventually_le_rounded_width (by linarith only [s.alpha_small] : (95/100:ℝ) < 1-(s.α:ℝ)/3) exponent
      (by norm_num : (0:ℝ)<1) 16,
    eventually_le_rounded_width exponent exponent (by norm_num : (0:ℝ)<1) 8] with n lengths hn head stripe floor
  intro r w bits paid
  let L := logWidth r n
  let pre := entryLiteral p (w+1) n (prefixCapacity r args regs w n+1)
  have hr := stretch_one b.ρ n
  have hL : 1 ≤ L := (indexWidths hr hn).1
  have smallW : (w:ℝ) ≤ (n:ℝ)^((s.τ:ℝ)/2000) := by
    change ((L^(E+2):ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast hL : (1:ℝ) ≤ L) power).trans lengths.logs
  have Lw : L ≤ w := Nat.le_self_pow (by omega : E+2 ≠ 0) L
  have wpos := hL.trans Lw
  have preW : pre ≤ C*w := calc
    _ ≤ (UniversalMachine.programPrefix p).length + (args+regs+12)*w + 12*L+16 := prefix_le p args regs w hr hn
    _ ≤ (UniversalMachine.programPrefix p).length*w + (args+regs+12)*w + 12*w+16*w :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ wpos) _) (Nat.mul_le_mul_left 12 Lw))
        (Nat.le_mul_of_pos_right _ wpos)
    _ = _ := by simp only [C,Nat.add_mul]
  have preScale : (pre:ℝ) ≤ (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) :=
    (show (pre:ℝ) ≤ (C:ℝ)*w by exact_mod_cast preW).trans
      (mul_le_mul_of_nonneg_left smallW (Nat.cast_nonneg _))
  have litRoom : 8*pre ≤ literal s.α n := by
    change (C:ℝ)*(n:ℝ)^((s.τ:ℝ)/2000) ≤ (1/8:ℝ)*literal s.α n at head
    exact_mod_cast (show (8:ℝ)*pre ≤ literal s.α n by linarith only [preScale,head])
  have low : 8 ≤ literal s.α n := by simpa only [Real.rpow_zero,mul_one,one_mul,literal,←Nat.cast_ofNat (R := ℝ),Nat.cast_le] using floor
  have nOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have count : 1 ≤ width n (95/100:ℝ) := Nat.le_floor (by simpa using Real.one_le_rpow nOne (by norm_num : (0:ℝ) ≤ 95/100))
  have str : stripeWidth bits r ≤ width n (95/100:ℝ) := max_le count ((ceilDiv_le_iff_le_mul hr).mpr paid)
  have bound : 16*width n (95/100:ℝ) ≤ literal s.α n := by
    have rounded : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(95/100:ℝ) := Nat.floor_le (by positivity)
    have rhs : (16:ℝ)*(n:ℝ)^(95/100:ℝ) ≤ (literal (s.α:ℝ) n:ℝ) := by
      simpa only [literal,one_mul] using stripe
    have cap : (16:ℝ)*width n (95/100:ℝ) ≤ literal s.α n :=
      (mul_le_mul_of_nonneg_left rounded (by norm_num : (0:ℝ) ≤ 16)).trans rhs
    exact_mod_cast cap
  exact ⟨by change pre < _; omega,stripe_capacity bits hr,by omega,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalGeometryComponents
section
/-! # Paying for the true sparse terminal emitter on the augmented geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- The total Boolean circuit and output width from the charged history and
the additional terminal emitter. The reserved profile is exactly the floor
of the geometry budget, independent of the current branch. -/
theorem geometry_size_of_components {n r hist active emit o field mult rows degree U : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (paid : ((mult*hist+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : hist+emit+o*field ≤ mult*hist+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    ((hist+emit+3*(reserve-active)+3+reserve+o*field:ℕ):ℝ) ≤
      ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve
  let Z := (r:ℝ)*(n:ℝ)^(92/100:ℝ)
  let L := logWidth r n
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have zpos : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) (Real.one_le_rpow one (by norm_num))
  have logs : 1 ≤ (L:ℝ)^degree := one_le_pow₀ (by exact_mod_cast (indexWidths hr hn).1)
  have reserveFit : (reserve:ℝ) ≤ Z := Nat.floor_le (by positivity)
  have padding : ((reserve-active:ℕ):ℝ) ≤ Z := ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le reserve active)).trans reserveFit
  have gates : ((hist+emit+o*field:ℕ):ℝ) ≤ Z + U*Z*(L:ℝ)^degree := by
    apply ((Nat.cast_le (α := ℝ)).mpr cost).trans
    rw [Nat.cast_add,Nat.cast_mul (U*rows),Nat.cast_mul U,Nat.cast_pow]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rowFit (Nat.cast_nonneg U)) (by positivity))
    exact ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_right (mult*hist) active)).trans paid
  have zlog : Z ≤ Z*(L:ℝ)^degree := le_mul_of_one_le_right (zero_le_one.trans zpos) logs
  rw [mul_assoc ((U:ℝ)+8) (r:ℝ) ((n:ℝ)^(92/100:ℝ))]
  change _ ≤ ((U:ℝ)+8)*Z*(L:ℝ)^degree
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at gates ⊢
  nlinarith only [gates,padding,reserveFit,zpos,zlog]

/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_geometry_component_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let g := (geometryTable history order fit emit x).size
        let bits := packetWords g reserve o field*w
        (GeometryAdviceRate.ticks g reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks g reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_geometry_reconstruction_charge degree power (U+8) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost g bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  exact clock hist ord fit emit x fieldPos (geometry_size_of_components hn hr paid rowFit cost)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBlankLayout
section
/-! # Choosing the signed header before the private routed payload and the live pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing VPVNP TeamScales TeamContraction JointHeader Routing
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- The same fixed header fits every chart reader at all sufficiently large
lengths. A preliminary layout has zero traffic and this positive header
extent, fixed before either input pin or a routed private assignment. Every
later true routing layout of this extent yields exactly the same header-only
exterior on the original physical wires. -/
theorem JointSchedule.eventually_blank_signed_layout (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let T := adv (adviceScale b.σ b.ρ n)
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {C : CommonField e aux q l size ord} (chart : AdvisedBranch C)
        [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
        ∃ blank : WireLayout (R+1) r (b.physical.link n),
          blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
          ∀ (later : WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
            (bits : List Bool) (old : bits.length=blank.header),
            exterior blank bits old (fun _ _ _ => false) =
              exterior later bits (old.trans same.symm) (fun _ _ _ => false) := by
  filter_upwards [b.eventually_lengths 0,b.eventually_startup_header,
    b.eventually_common_route_header (aux := aux) (q := q) cube adv poly c k] with n bounds fits header
  intro r R T symbols X blocks cap reserve tally l size ord C chart _ _ reader paid dim len
  have actual := header.2 chart reader paid
  have room : len ≤ r*b.physical.link n := fits _ actual.2.1
  let blank := headerOnly (List.replicate len false) bounds.teams.1 (by simpa using room)
  have length : blank.header=len := List.length_replicate
  refine ⟨blank,length,length.symm ▸ actual.1,rfl,?_⟩
  intro later same bits old
  exact (exterior_zero blank bits old).trans (exterior_zero later bits (old.trans same.symm)).symm

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryGateCeiling
section
/-! # A length-only gate ceiling for self-addressed geometry output

The seed compiler's measured Boolean bound determines the ceiling before
any absolute pointer is embedded. The four-way lowering and the physical
interpreter use this same ceiling for every choice of pins and emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Cover Packing PackedHistoryCircuit VPVNP.VerifierNetwork GeometryAdviceRate
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Public pre-lowering gate allowance depending only on the selected batch,
input length and fixed polynomial of the emitter. -/
noncomputable def geometryGateBudget (U degree r n : ℕ) : ℕ :=
  ⌊((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree⌋₊

/-- Actual reserved number of AND/NOT gate records in the physical packet. -/
noncomputable def geometryGateCeiling (U degree r n : ℕ) := 4*geometryGateBudget U degree r n

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V]

/-- Every admissible concrete frame fits one common gate allocation. The
output references and reserved profile also fit the numerical charge of that
same allocation. This estimate permits the frames to contain addresses
computed from the common ceiling itself. -/
theorem geometry_reserve_components {active o field mult rows degree U n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ V) (Fin o × Fin field)) (x : X → Bool)
    (paid : ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ))
    (cost : history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree) :
    let reserve := SeedPlan.profileReserve r n
    let ceiling := geometryGateCeiling U degree r n
    let t := geometryTable history order fit emit x
    t.size ≤ ceiling ∧ (t.reserve ceiling).size = ceiling ∧
      ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤
        (2*((U:ℝ)+8))*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
  intro reserve ceiling t
  let mass := ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree
  have charge := geometry_size_of_components hn hr paid rowFit cost
  have natCharge := Nat.le_floor charge
  change history.size+emit.size+3*(reserve-active)+3+reserve+o*field ≤ geometryGateBudget U degree r n at natCharge
  have gates : history.size+emit.size+3*(reserve-active)+3 ≤ geometryGateBudget U degree r n := by omega
  have admitted := (exportRows_size history order fit emit x).trans (Nat.mul_le_mul_left 4 gates)
  have aux : reserve+o*field ≤ geometryGateBudget U degree r n := by omega
  have cap : (geometryGateBudget U degree r n:ℝ) ≤ mass := Nat.floor_le (by positivity)
  refine ⟨admitted,t.reserve_size ceiling admitted,?_⟩
  have bound : ((geometryGateBudget U degree r n+reserve+o*field:ℕ):ℝ) ≤ mass+mass := by
    rw [Nat.add_assoc,Nat.cast_add]
    exact add_le_add cap (((Nat.cast_le (α := ℝ)).mpr aux).trans cap)
  apply bound.trans_eq
  dsimp only [mass]
  ring

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReservedGeometryClock
section
/-! # The reserved sparse geometry at the chosen joint batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}


/-- Combine the charged augmented history, the reserved profile and the terminal
routing-row polynomial on the same actual branch. A public projection charged
to the history can occur in the emitter through the fixed multiplier Q. -/
theorem JointSchedule.eventually_reserved_geometry_charge
    (b : JointSchedule.{u} s (E+1) dlog Q A B j) (degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let t := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start t)
      let J := (epochCopies S)^t*V
      let rows := routingRows (boundary S start t) cells J (R*V)
      let reserve := SeedPlan.profileReserve r n
      ∀ {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
        (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
        (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
        1 ≤ field → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
        history.size+emit.size+o*field ≤ mult*history.size+U*rows*(logWidth r n)^degree →
        let table := geometryTable history order fit emit x
        let ceiling := geometryGateCeiling U degree r n
        let bits := packetWords ceiling reserve o field*w
        table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
        (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks J R V:ℕ) <
          (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
          GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*(U+8)) (by positivity),
    eventually_compiled_dimensions S s,eventually_ge_atTop 1] with n clock dimensions hn
  intro r w R start V t cells J rows reserve X Y P _ _ _ active o field mult hist ord fit emit x fieldPos paid cost table ceiling bits
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := stretch_one b.ρ n
  have rr := (dimensions r hr).2.1
  have count := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at count
  rw [← count] at rr
  have rowFit : (rows:ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) := rr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) (Nat.cast_nonneg r))
  obtain ⟨rawSize,reservedSize,size⟩ := geometry_reserve_components hn hr hist ord fit emit x paid rowFit cost
  exact ⟨rawSize,reservedSize,clock fieldPos (Nat.le_refl ceiling) size⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfilePlacement
section
/-! # The signed profile's two physical stripes and its reserved geometry addresses

The signed reference is already carried in the single distributed reference bit.
The optional first stripe therefore has zero width. The second stripe stores the
whole reserved geometry table. Its inputs, outputs and resulting native memory
use the same allocation, after the seven-word demand rows on the true bottom grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA GeometryAdvice GeometryAdviceRate
open TeamContraction TeamContraction.ProcessorSlots VPVNP
open scoped Classical BorderVNP.Epoch.Cube

/-- The signed reference reader uses the dedicated one-bit field per processor. -/
def signedBootStripe (start : ℕ) : Stripe := ⟨start,0,0,0⟩

universe u
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxHeartbeats 1200000 in
/-- At a single threshold, every paid reserved table occupies the correct second
stripe and has an addressable end sentinel. The directory has exactly one row
per expanded leaf and initial tile, two true input fields and the selected
cover block width. All supplied gate numbers may already include padding. -/
theorem JointSchedule.eventually_signed_profile_placement (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (power : E+2 ≤ dlog) (physical : UniversalMachine.Program) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := freeStartWith physical r 32 64 w n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r w n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^epochs s.τ n*V
      ∀ (desc len copied reserve gates outputs bits : ℕ), (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r →
        1 ≤ bits → packetWords gates reserve outputs bits*w ≤ r*width n (95/100:ℝ) →
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let arena : StartupArena := ⟨R+1,r,lit,link,len,copied⟩
        let fresh := arena.next+7*dir.candidates
        let ell := stripeWidth (packetWords gates reserve outputs bits*w) r
        JointRoom dir start free (signedBootStripe start) (Allocation.stripe fresh reserve gates outputs bits (lit/4) ell) ∧
        Allocation.stop fresh reserve gates outputs bits w < 2^w := by
  filter_upwards [b.eventually_geometry_literal_stripe power physical 32 64,
    b.eventually_cube_startup_workspace cube,b.eventually_word_capacity 2 1,eventually_ge_atTop 1]
      with n stripes space cap hn
  intro r R w link lit start free V entries desc len copied reserve gates outputs bits head hc hb cost dir arena fresh ell
  have h := stripes _ cost
  have hs : start < lit/4 := h.1
  have hu : start ≤ lit := hs.le.trans (Nat.div_le_self ..)
  have hr : 1 ≤ r := stretch_one ..
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have exp : 1-(s.α:ℝ)/3 ≤ 1 := by linarith
  have litBound : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) exp)
  have cell := space dir len copied (r*n) reserve gates outputs bits head hc (Nat.mul_pos hr hn)
    (Nat.mul_le_mul_left _ litBound) le_rfl rfl rfl rfl (by exact Nat.le_refl 2) rfl rfl hb cost
  have bound : 2*(r*n+1)^1 < 2^w := cap.2.2.1
  refine ⟨⟨?_,le_rfl,hs.le,?_⟩,?_⟩
  · change start+(lit-start) = lit
    omega
  · exact h.2.2.2
  · have address : 2*r*n < 2^w := by
      rw [Nat.mul_assoc]
      simpa only [pow_one] using (Nat.mul_le_mul_left 2 (Nat.le_succ (r*n))).trans_lt (by simpa only [pow_one] using bound)
    exact cell.2.1.trans_lt address

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPlacementWords
section
/-! # Seven-word directory placement and the complete selected cell stride -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open Packing.RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {a extra E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- The placement writer can scan the whole actual stride, including its final sentinel.
The receiving and live pointer bases are the physical positions in the gate program's
packet. The estimate is simultaneous in the later private row width and all cell ranks. -/
theorem JointSchedule.eventually_selected_placement_words (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let V := CoverScale.sites (Epoch.Cube D) (CoverScale.initialDepth (Epoch.Cube D) r n)
      let entries := (epochCopies S)^(epochs s.τ n)*V
      ∀ (desc next profile gates outputs field cables cells : ℕ),
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) entries desc
        let fresh := next+7*dir.candidates
        let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs field
        let base := GeometryAdvice.Allocation.stop fresh profile gates outputs field w
        let tabs := bases origin cables cells entries
        desc ≤ n → base ≤ 2*r*n →
        cables*3+RoutingOutputs.count cables cells entries (dir.teams*V)+(cells+(entries+cells)+37) ≤ outputs →
        ∀ extent ≤ 3*(r*n)^2+1,
          Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w := by
  filter_upwards [b.eventually_directory_cover,b.eventually_word_capacity (32*32^4) 8,
    eventually_ge_atTop 1] with n cover space hn
  intro r R w V entries desc next profile gates outputs field cables cells dir fresh origin base tabs descFit baseFit output extent cap
  let U := r*n
  let Z := U+1
  have hr : 0 < r := stretch_one ..
  have nz : n ≤ U := Nat.le_mul_of_pos_left _ hr
  have Upos : 0 < U := Nat.mul_pos hr hn
  have Vpos := hr.trans_le cover.1
  have candidates : dir.candidates ≤ 2*U := by
    simpa only [U,Nat.mul_assoc] using (candidates_le_geometry_stop dir next profile gates outputs field w).trans baseFit
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have lit : dir.literal ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  let ξ := (s.τ:ℝ)/5
  have ξpos : 0 ≤ ξ := by dsimp only [ξ]; exact div_nonneg (by exact_mod_cast s.tau_pos.le) (by norm_num)
  have bound := exterior_links_le ξ dir.teams n
  have linkEq : dir.link = TeamScales.link ξ dir.teams n := by
    change b.physical.link n = TeamScales.link ξ (R+1) n
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
  have peers : (dir.teams-1)*dir.link ≤ n := by
    rw [linkEq]
    exact bound.trans (Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-ξ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)))
  have block : dir.block ≤ U := (ceilDiv_le_iff_le_mul Vpos).mpr (Nat.le_mul_of_pos_left _ Vpos)
  have site : dir.sites ≤ U := cover.2.1
  have stride : dir.stride ≤ 3*U := by
    change 2*dir.literal+(dir.teams-1)*dir.link ≤ 3*U
    omega
  have whole : controlsBase origin cables cells entries (dir.teams*V)+37 ≤ base := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at output ⊢
    change _ ≤ origin+outputs+GeometryOutput.packetCount profile gates outputs field*w+GeometryOutput.packetCount profile gates outputs field
    omega
  have tableFit : tabs.privatePairs ≤ 2*U ∧ tabs.livePairs ≤ 2*U := by
    dsimp only [tabs,controlsBase,bases] at whole ⊢
    have top : base ≤ 2*U := by simpa only [U,Nat.mul_assoc] using baseFit
    omega
  have un : U ≤ Z^2 := by
    rw [pow_two]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have larger : U^2 ≤ Z^2 := Nat.pow_le_pow_left (Nat.le_succ U) _
  have one : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have descFit₀ : dir.description ≤ n := descFit
  change extent ≤ 3*U^2+1 at cap
  have p : Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1 ≤ 32*Z^2 := by
    dsimp only [Directory.ISA.placementBound]
    omega
  change 32*(Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent+1)^4 < 2^w
  calc
    _ ≤ 32*(32*Z^2)^4 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left p 4)
    _ = (32*32^4)*Z^8 := by ring
    _ < _ := space.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end
