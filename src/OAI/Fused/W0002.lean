-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0379
import OAI.Fused.B0380x0
import OAI.Fused.B0286x10
import OAI.Fused.B0259
import OAI.Fused.B0305x0
import OAI.Fused.B0300x5

-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledSourceTemplate
section
/-!
# Source-visible stage templates for the native physical allocator

The finite bin system, Hecke word length, compiled candidate ordering and
deviation coefficient are chosen before the input packs or quotient depth.
The motion frames and the quantitative stage calibration use exactly the
same coefficient. A decoded child tuple can use its own labels and actual
wire-selected samples and receive a receipt on that exact stable ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

/-- A native source stage and its quantitative certificates. The compiled
motion coefficient used by the recurrence is the one actually certified
for the frame's returned samples. -/
structure SourceTemplate (e : PaidIdentity K D m) (h H ν : ℝ) (S : Finset (HyperbolicHost (Cube D))) where
  /-- Signed center and direction tolerance of this finite bin system. -/
  tolerance : ℝ
  /-- Actual finite relative bins and canonical lookup charts. -/
  bins : PreparedBins D S h tolerance
  /-- Prepared sample word length. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- The compiled deck trace is defined at positive output depths. -/
  floor_pos : 0 < floor
  /-- Constant controlling the true mean's Euclidean norm. -/
  mean : ℝ
  /-- Nonnegativity required in the quantitative recurrence. -/
  mean_nonneg : 0 ≤ mean
  /-- The exact radius constant supplied by the native sample circuit. -/
  motion : ℕ
  /-- The uniform per-step factor for both types of site record. -/
  record : ℕ
  /-- Quantified physical circuit guarantee for this very word length and radius. -/
  compiled : PreparedBins.CompiledAt.{u} bins word motion
  /-- Install on the actual decoded labels, selected samples and stable row embedding.
  The returned step determines both measured rows and all outgoing site records. -/
  run_selected : ∀ d ≥ floor, ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*word)), (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : PreparedBins.Labels bins (fun i => (child i).pack) (fun i => (child i).active)
        (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) word)
      (slot : (raw child).layout.Edge ↪ Fin rows), bins.SampleDeviation child L ω hk motion →
      ∃ s : Stage m bins.Bin d child, Nonempty (bins.DenseReceipt e child L ω slot s hk H ν mean motion record)

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- The public source stage supplies a concrete sorted crossing for each
child tuple and row injection. One may alternatively invoke its
`run_selected` with labels and samples read from a shared upstream frame. -/
theorem realize (d : ℕ) (hd : src.floor ≤ d) {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (slot : (raw child).layout.Edge ↪ Fin rows) :
    ∃ (L : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
      (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word)
      (s : Stage m src.bins.Bin d child),
        Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) := by
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hd) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨L,ω,src.run_selected d hd hk child prep L ω slot hdev⟩

/-- Geometric stage view used by the recurrence. Its bin and its successor
catalog are the actual native data of this source template. -/
noncomputable def asTemplate : StageTemplate e (Cube D) h H ν S where
  Bin := src.bins.Bin
  nextSites := src.bins.successorSites src.word e
  word := src.word
  floor := src.floor
  meanFactor := src.mean
  motionFactor := src.motion
  nonneg := ⟨src.mean_nonneg,Nat.cast_nonneg _⟩
  run := by
    intro d hd k hk P bits child prep rows slot
    obtain ⟨L,ω,s,⟨receipt⟩⟩ := src.realize d hd hk child prep slot
    refine ⟨s,?_,?_,⟨receipt.measure⟩,receipt.closure⟩
    · rw [receipt.trace.realizes]; rfl
    · intro c; rw [receipt.trace.realizes]; rfl

end SourceTemplate

/-- All geometric, record and compiled-sample parameters come from the
same prepared finite bin system. -/
theorem sourceTemplate_of_bins (e : PaidIdentity K D m) {η θ : ℝ} (B : PreparedBins D S h η)
    (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    Nonempty (SourceTemplate e h H ν S) := by
  obtain ⟨n,l,C,u,hu,hl,run⟩ := (B.eventually_dense_receipts e hm hh hH ht hθ hsafe hη).exists
  obtain ⟨N,compiled⟩ := PreparedBins.exists_compiledAt.{u} B n
  exact ⟨{
    tolerance := η
    bins := B
    word := n
    floor := l
    floor_pos := hl
    mean := u
    mean_nonneg := hu
    motion := N
    record := C
    compiled := compiled
    run_selected := fun d hd {_ _} hk {_ _} child prep L ω slot dev =>
      run d hd hk child prep L ω slot N dev }⟩

/-- Source path retaining all true bin, motion frame and record interfaces. -/
abbrev SourcePath (b : ℕ) (e : PaidIdentity K D m) (h H ν : ℝ) :=
  Adaptive.PreparedPath b (SourceTemplate e h H ν) (fun _ src => src.bins.successorSites src.word e)

/-- Projecting the path into its geometric recurrence view retains exactly
the source bins and public samples at each index. -/
noncomputable def SourcePath.asPath {b : ℕ} (path : SourcePath b e h H ν) :
    StagePath b e (Cube D) h H ν :=
  ⟨path.catalog,fun i => (path.pattern i).asTemplate,path.next⟩

/-- A fixed short radius and a source-visible path for every finite round count
and every initial relative catalog, before the fan-in and quotient depth. -/
theorem exists_source_path (e : PaidIdentity K D m) (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ b (S : Finset (HyperbolicHost (Cube D))),
      ∃ path : SourcePath b e h H ν, path.catalog 0 = S := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro b S
  apply Adaptive.exists_prepared_path
  intro S'
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S'
  exact sourceTemplate_of_bins e B hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSourceSelectedPath
section
/-!
# Installing the compiled choices of a whole source path

A selected stage records its actual decoded labels and frame-selected
samples. Choosing such data at every child tuple yields one program whose
input cable order, receipt, site record factor and stored histogram rows all
refer to those selections. The equality of scheduled depths is explicit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- Publicly decoded endpoint labels and the selected sample for every
child, with the deviation certificate supplied by the sample frame. -/
structure Selection (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (hk : 0 < k) where
  /-- The common label bank determined from the actual old endpoints. -/
  labels : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
    (PreparedBins.childSites child)
  /-- Frame-selected word, factor permutation and posttranslation of each child. -/
  sample : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word
  /-- The true finite sample law gives this deviation for those exact labels. -/
  bound : src.bins.SampleDeviation child labels sample hk src.motion

/-- The very same public selection at an arithmetically equal scheduled
input level. Eliminating the level equality recovers the literal labels
and samples without any address permutation. -/
def SelectionAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) : Type := by
  subst old
  exact src.Selection child hk

/-- The physical receipt of a prescribed selection and row directory at
the scheduled input level. -/
def ReceiptAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child))
    (s : Stage m src.bins.Bin d child) : Prop := by
  subst old
  let selected : src.Selection child hk := sel
  exact Nonempty (src.bins.DenseReceipt e child selected.labels selected.sample dir.number s hk H ν
    src.mean src.motion src.record)

/-- Existence of public selections on every admissible tuple, by the actual
compiled radius chosen by the source template. -/
theorem exists_selectionAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
    Nonempty (src.SelectionAt he child hk) := by
  subst old
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hf) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨⟨L,ω,hdev⟩⟩

/-- Install precisely the selection supplied at the scheduled level and
the incoming directory, preserving its physical quantitative witnesses. -/
theorem installAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child)) :
    ∃ s : Stage m src.bins.Bin d child,
      s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧
      (src.ReceiptAt he child hk sel dir s ∧ s.RecordFactor e src.record) ∧
      ∀ q : s.Index e, Catalog.PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  let selected : src.Selection child hk := sel
  obtain ⟨s,⟨R⟩⟩ := src.run_selected d hf hk child prep selected.labels selected.sample dir.number selected.bound
  refine ⟨s,?_,?_,⟨R.measure⟩,⟨⟨R⟩,R.records⟩,R.closure⟩
  · rw [R.trace.realizes]; rfl
  · intro x; rw [R.trace.realizes]; rfl

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ)

/-- Arithmetic depth agreement between the schedule and the source motion table. -/
theorem stepDepth (i : Fin b) :
    p.asPath.depth last high i.val = p.asPath.depth last high (i.val+1) + 2*(p.pattern i).word :=
  Adaptive.Levels.step_depth (fun j => (p.pattern j).word) _ _ i

variable (before : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
    CableSlots (raw fun j => (c j).val))
variable (after : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack)

set_option maxHeartbeats 1200000 in
/-- Choose the exact normalized program for a prescribed public selection
and both actual row directories. Its saved states and all returned receipts
are indexed by the same physical histogram. -/
theorem program_selected (hk : 0 < k) (hf : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (sel : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val) hk) :
    ∃ F : p.asPath.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (p.pattern i).mean (p.pattern i).motion)) ∧
      (∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val), (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c)
        (before i c) (F.stage i c) ∧ (F.stage i c).RecordFactor e (p.pattern i).record) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  refine p.asPath.exists_program_with last high before after hk (fun i c s =>
    (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c) (before i c) s ∧
      s.RecordFactor e (p.pattern i).record) ?_
  intro i c
  exact (p.pattern i).installAt (p.stepDepth last high i) (hf i) hk (fun j => (c j).val)
    (fun j => (c j).property) (sel i c) (before i c)

end SourcePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
section
/-!
# Replaying actual retained records through a publicly normalized program

Each chosen dense histogram produces its own sewn fields on the actual
first, sorted input. Its saved result has a second specified public row
injection. The latter preserves every per-tile record count. Recursion
down the attained profile index uses its very child selectors, so separate
occurrences of a leaf may carry distinct input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual public destination row numbers and dense stored result at every histogram. -/
structure SaveNames where
  /-- Length of the actual public destination cable directory. -/
  capacity : ∀ (i : Fin b) (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Distinct actual physical cables have distinct directory rows. -/
  number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    ((F.stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q)
  /-- The saved physical state is precisely the sewn output reordered by these rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    view (i.val+1) (F.advance i c q) = ((F.stage i c).result e q).dense (number i c q)

/-- Transfer the sewn fields through the second public ordering at save time. -/
noncomputable def saveData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  transferData (S.stored i c q).symm
    ⟨(F.stage i c).resultPrior e q (fun j => (r j).prior),
      (F.stage i c).resultPayload e q (fun j => (r j).payload)⟩

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

/-- The actual ordinal in a normalized public profile tree above a flat input subarray. -/
abbrev FlatHist (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) :=
  (F.system.histories n hn (leavesEquiv k _ n flat)).Index

/-- Stored physical pack on the original history ordinal. -/
noncomputable def flatPack (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (q : F.FlatHist n hn flat) :=
  view n ((F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term q))

set_option maxHeartbeats 2000000 in
/-- Evaluate the sewn public and expanded record maps on the exact selected dense histogram,
then store them using that histogram's actual second row numbering. -/
noncomputable def replayRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveData S i c q.2 r

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords
section
/-!
# Original and returned site records for the normalized dense program

The initial equality subdivision installs records on the actual flat
leaves. Each true dense histogram replays its own normalized steps and
destination saves. Final site rounding and flat port labelling preserve the
per-tile cap with the same fixed factor as in the geometric epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Actual sewn fields carried by a true dense terminal histogram above the original site leaves. -/
noncomputable def siteRecords (S : F.SaveNames) {L δ : ℝ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (q : F.Hist flat) :
    RecordData (F.terminal flat q).pack.layout :=
  F.replayRecords S b le_rfl flat (fun i => (sites i).installedData (fields i)) q

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

/-- Every intermediate normalized physical state has the same bound, for every choice of
a subarray of the original site leaves and every actual public profile of that subtree. -/
theorem intermediateSiteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {L δ : ℝ} (H : ℕ) {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ b) (pick : Fin (k^n) → Fin (k^b)) (q : F.FlatHist n hn (flat ∘ pick)) :
    RecordsWithin (F.flatPack n hn (flat ∘ pick) q)
      (F.replayRecords S n hn (flat ∘ pick) (fun i => (sites (pick i)).installedData (fields (pick i))) q)
      ex (epochRecordFactor I L δ (fun i => C i*k) H*(1+M)) := by
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have hf : 0 < factor := Nat.add_pos_left (by decide) _
  have old := fun i => (sites (pick i)).installedData_within (fields (pick i)) ex M (hin (pick i))
  have replay := F.replayRecords_bound S C cert ex init hinit n hn (flat ∘ pick)
    (fun i => (sites (pick i)).installedData (fields (pick i))) old q
  intro t
  apply (replay t).trans
  calc
    factor^n*init ≤ factor^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf hn)
    _ ≤ (1+H)*(factor^b*init) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold epochRecordFactor; dsimp only [factor,init]; ring

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseExecution
section
/-!
# Public choices and stored histories of a site-to-site epoch

The prepared path retains each real bin system and its compiled selector.
An execution records the supplied input row order, the actual selected
motion, the stable output numbering, and the final site motion. Thus the
ports, charges, site routes and record counts all refer to one concrete
adaptive history, including its dense storage layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed constants and finite public tables before any absolute level or input pack is chosen. -/
structure SiteSchedule where
  /-- Site move budget at both epoch boundaries. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- All of the fixed routing generators fit the public move budget. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Common short scale of geodesic subdivision. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  /-- Radius used to prove the crossing saving. -/
  saving : ℝ
  /-- Relative endpoint tolerance used to prove the crossing saving. -/
  tolerance : ℝ
  /-- Number of physical combining rounds in the epoch. -/
  rounds : ℕ
  rounds_pos : 0 < rounds
  /-- Number of input packs at each combining node. -/
  fanIn : ℕ
  fanIn_two : 2 ≤ fanIn
  /-- Each finite bin system with the actual native selector and its calibrated deviation. -/
  source : SourcePath rounds e radius saving tolerance
  initial_catalog : source.catalog 0 = SiteRoutes.startingSites (Cube D) budget radius
  /-- Fixed word length reserved for the last site motion. -/
  last : ℕ
  /-- Number of candidate one-factor final motions. -/
  motions : ℕ
  /-- The final one-factor motion table. -/
  matrix : Fin motions → SL
  clears : ∀ i, Clears (matrix i) last
  hasMotion : Nonempty (Cube D → Fin motions)
  /-- Final local record multiplier. -/
  finalCap : ℕ
  /-- Coefficient converting geodesic length to final site width. -/
  finalWidth : ℝ
  /-- Coefficient converting geodesic midpoint concentration to site incidence. -/
  finalConcentration : ℝ
  /-- Minimal output offset for all preparations. -/
  floor : ℕ
  /-- Site incidence weight. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- Additive coefficient per tile in the input cover. -/
  error : ℝ
  error_pos : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- Positive number of packs at each combining node. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.fanIn_two

/-- Complete congruence level drop, including the final motion. -/
def drop := Levels.totalDrop (fun i => (S.source.pattern i).word) S.last

/-- Starting level when the final stored site routes use offset d+1. -/
def high (d : ℕ) := d+1+S.drop

/-- Scheduled level of stage j in this actual epoch. -/
noncomputable def level (d j : ℕ) := S.source.asPath.depth S.last (S.high d) j

/-- The last site rounding operates at the exact required congruence level. -/
theorem finish_level (d : ℕ) : S.level d S.rounds+1 = d+2+2*S.last := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last S.rounds+1 = _
  rw [Levels.finish]
  unfold high; omega

/-- Publicly tracked admissible states on the chosen sequence of levels. -/
abbrev State (d : ℕ) (P : Type) (bits : P → ℕ) (j : ℕ) :=
  S.source.asPath.State P bits S.fanIn S.last (S.high d) j

/-- The input row request at each actual child tuple. -/
abbrev InputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), CableSlots (raw fun j => (c j).val)

/-- The requested public storage rows at each particular attained profile. -/
abbrev OutputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val)
    (s : Stage m (S.source.pattern i).bins.Bin (S.level d (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack

/-- The actual decoded integral labels and the selected compiled whole-pack samples. -/
abbrev Selections (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val),
    (S.source.pattern i).SelectionAt (S.source.stepDepth S.last (S.high d) i) (fun j => (c j).val) S.positiveFanIn

/-- Apply one particular product motion to each site of a terminal pack. -/
noncomputable def terminalMove {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) (v : p.pack.layout.Site) :=
  productMotion (d+2) (Equiv.refl _) (fun i => S.clears (σ i)) (levelCast (S.finish_level d) (p.site v))

/-- The final publicly scored choice has no larger rounded width than any candidate. -/
def Minimizes {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) : Prop :=
  ∀ τ, terminalScore p.pack (S.terminalMove p σ) p.active ≤ terminalScore p.pack (S.terminalMove p τ) p.active

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

/-- The installed normalized program on prescribed physical input rows, storage
rows and compiled sample selections. All measurements use this one program. -/
structure SiteMachine (d : ℕ) (P : Type) (bits : P → ℕ) where
  /-- Sparse input rows actually used by the sorted allocator. -/
  before : S.InputRows d P bits
  /-- Sparse rows used when each output is stored. -/
  after : S.OutputRows d P bits
  /-- Labels and samples actually requested by the public computation. -/
  select : S.Selections d P bits
  /-- Actual adaptive program on those specific inputs and output profiles. -/
  F : S.source.asPath.ProgramAt P bits S.fanIn S.last (S.high d)
  names : ∀ i c, (F.stage i c).rowCount = (before i c).rows ∧
    ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val
  measured : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
    (S.source.pattern i).mean (S.source.pattern i).motion)
  receipt : ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), (S.source.pattern i).ReceiptAt (S.source.stepDepth S.last (S.high d) i)
    (fun j => (c j).val) S.positiveFanIn (select i c) (before i c) (F.stage i c)
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  stored : ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number)

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

/-- The actual destination directory consumed by record replay. -/
noncomputable def saveNames : M.F.SaveNames where
  capacity := fun i c q => (M.after i c (M.F.stage i c) q).rows
  number := fun i c q => (M.after i c (M.F.stage i c) q).number
  stored := M.stored

end SiteMachine

/-- One full normalized execution, including the particular minimizing terminal
motion, the true origin addresses, and the retained charged slots. -/
structure SiteExecution [Fintype P] (M : SiteMachine S d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) where
  /-- Actual subdivided leaf states, in row-major order. -/
  flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0
  /-- Original site pack and equality subdivision at every leaf. -/
  initialSites : ∀ i, InitialSites (flat i).val S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The public terminal selector in each true histogram. -/
  selected : M.F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ i, S.Minimizes (M.F.terminal flat i) (selected i)
  /-- Actual site routes and bounds on every attained terminal network. -/
  out : ∀ i : M.F.Hist flat, SiteOutput (M.F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (M.F.terminal flat i) (selected i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := M.F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (route j).potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : M.F.Hist flat, (flattenPack S.rounds (M.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

/-- Enumerate the true stored dense histograms at their finite output ordinals. -/
noncomputable def enum := (Fintype.equivFin (M.F.Hist run.flat)).symm

/-- Ordinary flat site packs with the calibrated potential and tensor sum, from these same histograms. -/
noncomputable def expansion : Shortening.SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (M.F.Hist run.flat)
  pack j := flattenPack S.rounds (M.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans
    (run.enum.sum_comp (fun i => (flattenPack S.rounds (M.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedSiteExecution
section
/-!
# Site executions on states retaining every public pin

The placement of a state is a projection of the stored public data. The
stage may examine all those data when choosing rows and motions. This
execution therefore uses the histogram of the actual program with its
complete state, even when two different pin arrays have identical geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (d : ℕ)

namespace SiteSchedule

/-- The absolute starting level and every source cutoff permit the actual
compiled preparation. -/
def FitsLevels : Prop :=
  S.level d 0 = S.high d ∧ ∀ i : Fin S.rounds, (S.source.pattern i).floor ≤ S.level d (i.val+1)

/-- The input subdivision, with its original routes, values and potentials,
is available for any choice of incoming public site networks. -/
def HasLeaves : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ f : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
    ∃ init : ∀ i, InitialSites (f i).val S.budget S.radius_pos,
      (∀ i, (init i).pack = input i) ∧ (∀ i, (init i).routes.potential S.weight = (route i).potential S.weight) ∧
      ∀ i, HEq (init i).routes (route i)

/-- The complete data of any public state are accessible to the program,
whose geometry is read through this projection. -/
abbrev GeometricView (P : Type) (bits : P → ℕ) (states : ℕ → Type u) :=
  ∀ j, states j → PlacedPack D (Port S.fanIn P j) (width bits S.fanIn j) K (Cube D) (S.level d j)

/-- The normalized program whose branching depends on the actual enriched
child data and saves its corresponding state on each individual branch. -/
abbrev EnrichedProgram {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    (view : S.GeometricView d P bits states) := Program (B := fun i => (S.source.pattern i).bins.Bin) e view

variable {S d} {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (σ : F.Hist flat → Cube D → Fin S.motions)

/-- The final sites at the prescribed motion, with exact retained addresses,
charged slots, integral moves, potential and free-label tensor. -/
structure EnrichedOutput [Fintype P] where
  /-- Routes assigned to each actual enriched terminal state. -/
  out : ∀ i, SiteOutput (F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (F.terminal flat i) (σ i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (initial j).routes.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks (fun j => (initial j).pack)).tensor x =
    ∑ i : F.Hist flat, (flattenPack S.rounds (F.terminal flat i).pack).tensor x

/-- The same fixed calibration works for every richer representation whose
actual stages satisfy the physical measurements and whose public saves
use their actual cable directories. -/
def RunsEnriched (S : SiteSchedule e) (d : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (view : S.GeometricView d P bits states)
    (F : S.EnrichedProgram d view),
    (∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a)) →
    (∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) →
    F.SaveNames →
    ∀ (flat : Fin (S.fanIn^S.rounds) → states 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
      (σ : F.Hist flat → Cube D → Fin S.motions), (∀ i, S.Minimizes (F.terminal flat i) (σ i)) →
      Nonempty (EnrichedOutput F flat initial σ)

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedSiteEpoch
section
/-!
# Uniform calibrated geometry on the complete public state

One fixed site schedule works on any public representation of the actual
input and successor networks. The inequalities and final tensor sum use
the same histogram as the representation's program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K]

set_option maxHeartbeats 1600000 in
/-- One calibrated schedule for every admissible enriched-state program,
at every deep enough level, with its actual public terminal motions. -/
theorem exists_enriched_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{u,v} d := by
  let I := Cube D
  obtain ⟨C,hC,setup⟩ := terminal_catalog_minimum
  obtain ⟨L,hL,hgen,final⟩ := setup I (1/4) (by norm_num)
  let A : ℝ := Fintype.card I*C
  obtain ⟨ν,hν,H,hH,cal⟩ := site_calibration (I := I) e hm
  obtain ⟨b,hb,coeff⟩ := cal L A hL.le (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨h,hh,hs,prepare⟩ := exists_source_path e hm hH hν
  obtain ⟨source,hinit⟩ := prepare b (SiteRoutes.startingSites I L h)
  let path := source.asPath
  obtain ⟨V,hV,segment⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  obtain ⟨a,t,cap,Cout,u,clears,hout,ht,finish⟩ := final V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := coeff hh (fun i => (source.pattern i).bins.Bin)
    (fun i => (source.pattern i).mean) (fun i => ((source.pattern i).motion : ℝ)) Cout
    (fun i => (source.pattern i).mean_nonneg) (fun i => Nat.cast_nonneg _) hout
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let floor := max startFloor (∑ i, (source.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hs,H,ν,b,hb,k,hk2,source,hinit,a,t,u,clears,ht,cap,A,Cout,
    floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd
  let high := S.high d
  have hhigh : path.threshold a 1 ≤ high := by
    change S.drop + (1 + ∑ i, (source.pattern i).floor) ≤ d+1+S.drop
    have hf : (∑ i, (source.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨hstart,_,floors,vol⟩ := path.levels_at_start a high 1 hhigh
  refine ⟨⟨hstart,floors⟩,?_,?_⟩
  · intro P bits input route
    exact leaves (k := k) (bits := bits) weight a high hstart
      (by change startFloor ≤ d+1+S.drop+1; have := (le_max_left startFloor _).trans hd; omega)
      hinit input route
  · intro P fp bits states view F valid measured names flat initial σ hmin
    have canon (i : F.Hist flat) : (F.terminal flat i).canonical :=
      F.terminal_canonical hb (F.saved_canonical (fun j c q => ⟨names.capacity j c q,names.number j c q⟩)
        names.stored) flat i
    have fits (i : F.Hist flat) : FitsCatalog (F.terminal flat i) V (1/4) := by
      let state := (F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i)
      change FitsCatalog (view b state) V (1/4)
      intro c
      obtain ⟨act,distinct⟩ := ((view b state).active_iff c.val).mp c.property
      have short := (valid state).short _ act
      exact ⟨short.trans (by change 2*h ≤ 1/4; linarith),
        segment _ _ _ ((valid state).sites _) ((valid state).sites _) distinct short⟩
    have finalData (i : F.Hist flat) :=
      finish (S.finish_level d) (F.terminal flat i) (canon i) (fits i) (σ i) (hmin i)
    choose out origins charges first using finalData
    let depth := path.depth a high
    have maxTile (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
      exact_mod_cast vol (i.val+1)
    obtain ⟨bound,tensor⟩ := round depth view F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
      maxTile measured flat initial out
    exact ⟨⟨out,origins,charges,first,bound,tensor⟩⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteEpoch
section
/-!
# Site shortening on the actual public rows and chosen terminal motions

One schedule fixes the finite stage bins, compiled frame selectors, terminal
motion catalog, congruence drop, fan-in, potential weight and error term.
For every permitted absolute level, every specified row order and valid
compiled selection produces its own normalized program. Every minimizing
final motion yields a site execution of that same program with the exact
formal tensor and the bounds of (6.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

variable (S : SiteSchedule e) (d : ℕ) (P : Type) (bits : P → ℕ)

/-- The prepared public program installs precisely the requested source labels,
whole-pack samples, incoming slot order and saved outgoing slots. -/
def HasPrograms : Prop :=
  Nonempty (S.Selections d P bits) ∧
    ∀ (before : S.InputRows d P bits) (after : S.OutputRows d P bits) (sel : S.Selections d P bits),
      ∃ M : SiteMachine S d P bits, M.before = before ∧ M.after = after ∧ M.select = sel

variable {d P bits} [Fintype P]

/-- Each input tuple has its genuine subdivided leaves, and the site output may
use any specified true minimizing final motion on each attained histogram. -/
def RunsInputs (M : SiteMachine S d P bits) : Prop :=
  ∀ (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
      ∀ (σ : M.F.Hist flat → Cube D → Fin S.motions),
        (∀ i, S.Minimizes (M.F.terminal flat i) (σ i)) →
        ∃ run : SiteExecution S M input route, run.flat = flat ∧ HEq run.selected σ

omit [Fintype P] in
/-- The finite terminal score always has a minimizing product motion. -/
theorem exists_minimum (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) :
    ∃ σ, S.Minimizes p σ := by
  have := S.hasMotion
  let f := fun σ => terminalScore p.pack (S.terminalMove p σ) p.active
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨σ,fun τ => hs τ (Finset.mem_univ τ)⟩

/-- The specified public choices admit a complete physical execution for any
tuple of input packs, without postulating a successful terminal selector. -/
theorem RunsInputs.exists_run {M : SiteMachine S d P bits} (runs : S.RunsInputs M)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) :
    Nonempty (SiteExecution S M input route) := by
  obtain ⟨flat,exec⟩ := runs input route
  choose σ hσ using fun i : M.F.Hist flat => S.exists_minimum (M.F.terminal flat i)
  obtain ⟨run,_,_⟩ := exec σ hσ
  exact ⟨run⟩

end SiteSchedule

set_option maxHeartbeats 1300000 in
/-- Fully quantified public site epoch with a single finite schedule before
the absolute level, every network and every field entry. Its programs retain
the source selectors and use the dense slot order supplied by the caller. -/
theorem exists_site_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : SiteMachine S d P bits, S.RunsInputs M := by
  obtain ⟨S,hs⟩ := exists_enriched_executions e hm
  refine ⟨S,?_⟩
  intro d hd P fp bits
  obtain ⟨fits,leaves,enriched⟩ := hs d hd
  let source := S.source
  let high := S.high d
  have hk := S.positiveFanIn
  constructor
  · refine ⟨⟨fun i c => ?_⟩,?_⟩
    · exact ((source.pattern i).exists_selectionAt (source.stepDepth S.last high i) (fits.2 i) hk
        (fun j => (c j).val) (fun j => (c j).property)).some
    · intro before after sel
      obtain ⟨F,names,measure,receipt,stored⟩ := source.program_selected S.last high before after hk fits.2 sel
      exact ⟨⟨before,after,sel,F,names,measure,fun i c => (receipt i c).1,fun i c => (receipt i c).2,stored⟩,
        rfl,rfl,rfl⟩
  · intro M input route
    obtain ⟨flat,initial,orig,oldCost,oldRoutes⟩ := leaves input route
    refine ⟨flat,?_⟩
    intro σ hmin
    let view := fun j (p : S.State d P bits j) => p.val
    obtain ⟨out⟩ := enriched view M.F (fun p => p.property) M.measured M.saveNames flat initial σ hmin
    refine ⟨⟨flat,initial,orig,oldRoutes,σ,hmin,out.out,out.origins,out.charges,out.first,?_,?_⟩,rfl,HEq.rfl⟩
    · intro i
      rw [← funext oldCost]
      exact out.bound i
    · intro x
      rw [← funext orig]
      exact out.tensor x

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedEpoch
section
/-! # Compiled count words of the normalized site execution

The native output ordinal enumerates a dense physical history. Projecting
the verifier states onto that machine identifies the same local choices,
in the same tree order, and the same densely stored terminal network.
The surrounding frames subdivide the actual inputs and place this root
on the sites of the specified execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive Physical VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace Program

variable {k b : ℕ} {I P : Type} [Fintype I] {bits : P → ℕ} {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view)
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed F.system good)

/-- Use the genuine dense-input program on physically admissible states.
The sorted stage and its profile on every such child tuple are unchanged. -/
noncomputable def restrict : Normalized.Program (B := B) e
    (fun n (a : {a // good n a}) => view n a.val) where
  stage i c := F.stage i (Subtype.val ∘ c)
  advance i c q := ⟨F.advance i (Subtype.val ∘ c) q,closed i.val i.isLt _ (fun a => (c a).property) q⟩
  sound i c q := F.sound i (Subtype.val ∘ c) q

/-- The normalized bounded codec acts on the exact adaptive restriction. -/
theorem restrict_system : (F.restrict good closed).system = Capacity.restrict F.system good closed := rfl

end Program

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {M : SiteMachine S d P bits} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    {A : ℕ → Type*} {R : System S.fanIn S.rounds A} (p : Projection R M.F.system)
    (leaf : Fin (S.fanIn^S.rounds) → A 0) (hleaf : ∀ i, p.physical 0 (leaf i) = run.flat i)

/-- Native output number of the dense epoch as the exact recursive history
of its verifier state. The correspondence at each node is supplied by the projection. -/
noncomputable def ordinal : Fin run.expansion.terms ≃ (flatChoice R leaf).Index :=
  run.enum.trans (p.flat leaf run.flat hleaf).index.symm

/-- The final network is exactly the stored physical network for this numbered
term, including its layout, tensor tables, site placement and charged segments. -/
theorem ordinal_root (q : Fin run.expansion.terms) :
    (p.physical S.rounds ((flatChoice R leaf).term (run.ordinal p leaf hleaf q))).val =
      M.F.terminal run.flat (run.enum q) := by
  let corr := p.flat leaf run.flat hleaf
  have h := corr.root (corr.index.symm (run.enum q))
  rw [corr.index.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Actual fixed count fields of all branches in this physical output ordinal. -/
noncomputable def word {G : ℕ → Type} (C : Codec R G) (q : Fin run.expansion.terms) :
    Slot S.fanIn G S.rounds → Bool :=
  flatWord C leaf (run.ordinal p leaf hleaf q)

/-- Distinct native ordinals have distinct full profile words. -/
theorem word_injective {G : ℕ → Type} (C : Codec R G) :
    Function.Injective (run.word p leaf hleaf C) :=
  (flatWord_injective C leaf).comp (run.ordinal p leaf hleaf).injective

/-- The wrapped epoch accepts exactly these native count words. Its public
state represents the actual returned pack and integral site routes of that
same ordinal, after the supplied physical input and terminal transformations. -/
theorem correct {G W : ℕ → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (W i)] {X V : Type}
    [Fintype X] [Fintype V] (C : Codec R G) (rep : Represents A W) (step : Steps S.fanIn S.rounds W G)
    (ok : LocalCorrect C rep step) (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0))
    (post : Frame (X ⊕ W S.rounds) V) (x : X → Bool)
    (result : (V → Bool) → (pack : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes pack (Cube D) (d+1) S.budget → Prop)
    (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (leaf i))
    (finish : ∀ (i : M.F.Hist run.flat) z a, rep S.rounds z a →
      (p.physical S.rounds a).val = M.F.terminal run.flat i →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (M.F.terminal run.flat i).pack)
        (run.out i).routes.flatten)
    (g : Slot S.fanIn G S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word p leaf hleaf C q) ∧
    ∀ q, g = run.word p leaf hleaf C q →
      result (fun j => f.eval (Sum.elim x g) (.inl j)) (run.expansion.pack q) (run.expansion.routes q) := by
  intro f
  let idx := run.ordinal p leaf hleaf
  have tree := flatEpoch_correct C rep step ok leaf (fun i j => pre.eval x (i,j)) start g
  constructor
  · rw [show f.eval (Sum.elim x g) (.inr ()) = _ from wrappedEpoch_flag pre step post x g,tree.1]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨idx.symm a,?_⟩
      change g = flatWord C leaf (idx (idx.symm a))
      rwa [idx.apply_symm_apply]
    · rintro ⟨q,hq⟩
      exact ⟨idx q,hq⟩
  · intro q hq
    rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
    exact finish (run.enum q) _ _ (tree.2 (idx q) hq) (run.ordinal_root p leaf hleaf q)

variable (good : ∀ j, S.State d P bits j → Prop) (closed : Capacity.Closed M.F.system good)
    (bounded : ∀ i, good 0 (run.flat i)) {w : ℕ → ℕ}

/-- Canonical count word for the actual dense execution when only admissible
physical children satisfy the public count capacity. -/
noncomputable def boundedWord (room : (M.F.restrict good closed).Fits w) (q : Fin run.expansion.terms) :=
  run.word (Projection.capacity M.F.system good closed) (fun i => ⟨run.flat i,bounded i⟩) (fun _ => rfl)
    ((M.F.restrict good closed).codec room) q

/-- The bounded public count words still distinguish all original dense ordinals. -/
theorem boundedWord_injective (room : (M.F.restrict good closed).Fits w) :
    Function.Injective (run.boundedWord good closed bounded room) :=
  run.word_injective (Projection.capacity M.F.system good closed) _ _ ((M.F.restrict good closed).codec room)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDenseFactory
section
/-! # Public packing factory for the actual sorted cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense



variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The level-specific sorted machine precedes each child tuple. Its run
keeps the actual directory, histograms and attained minimizing terminal move. -/
structure Programs where
  /-- Fixed public schedule with its true sorted rows and finite stage choices. -/
  machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
    PackedHistoryCircuit.Normalized.SiteMachine S d P bits
  /-- Same public machine evaluated at each legal child tuple. -/
  run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    PackedHistoryCircuit.Normalized.SiteExecution S (machine d hd P bits) input route

/-- The public program can use the specified row requests and selections
from the compiler. Subsequent quantitative and tagged proofs work on those
actual machines and their selected executions. -/
theorem exists_programs
    (cert : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits, S.RunsInputs M)
    (before : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.InputRows d P bits)
    (after : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.OutputRows d P bits)
    (sel : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Selections d P bits) :
    ∃ U : Programs S, ∀ d hd P (fp : Fintype P) bits,
      (@U.machine d hd P fp bits).before = @before d hd P fp bits ∧
      (@U.machine d hd P fp bits).after = @after d hd P fp bits ∧
      (@U.machine d hd P fp bits).select = @sel d hd P fp bits := by
  let choose := fun d hd P (fp : Fintype P) bits =>
    (@cert d hd P fp bits).1.2 (@before d hd P fp bits) (@after d hd P fp bits) (@sel d hd P fp bits)
  let U : Programs S := ⟨fun d hd P fp bits => (choose d hd P fp bits).choose,
    fun d hd P fp bits input route =>
      (PackedHistoryCircuit.Normalized.SiteSchedule.RunsInputs.exists_run S
        ((@cert d hd P fp bits).2 _) input route).some⟩
  exact ⟨U,fun d hd P fp bits => (choose d hd P fp bits).choose_spec⟩

end Dense

/-- Physical outer factory using the real normalized histogram expansion.
No change of scalar field or replacement of the sorted cable order occurs. -/
noncomputable def ofDenseSchedule {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    (program : Dense.Programs S) : Factory D K where
  L := S.budget
  hL := S.budget_pos
  generators := S.generators
  stages := S.rounds
  stages_pos := S.rounds_pos
  k := S.fanIn
  k_two := S.fanIn_two
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.weight_pos
  E := S.error
  E_pos := S.error_pos
  choose d hd _ _ _ input route := (program.run d hd _ _ input route).expansion

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI
end
