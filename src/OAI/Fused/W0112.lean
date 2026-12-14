-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0102
import OAI.Fused.W0098
import OAI.Fused.W0053
import OAI.Fused.W0099
import OAI.Fused.W0072a
import OAI.Fused.W0067a
import OAI.Fused.W0009

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedReturn
section
/-! # Returning the complete frozen root tape through a physical epoch

The selected minimizing frame already returns the geometry and the two
site-width columns. Aliasing the full root tape adds no gates and forwards
its row flags, sparse site IDs, and immutable public field bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open VPVNP.VerifierNetwork

variable {k : ℕ} {X Y Z OldTape RootTape : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype OldTape] [Fintype RootTape] (post : Frame ((Fin k × X) ⊕ Y) Z)

/-- Apply the existing return on its geometric and width pins and forward the root's frozen tape. -/
noncomputable def forwardRoot :
    Frame ((Fin k × (X ⊕ OldTape)) ⊕ (Y ⊕ RootTape)) (Z ⊕ RootTape) :=
  let select := Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape)
  (post.subst (Frame.initial select)).withInput.select (Sum.elim Sum.inr (fun t => .inl (.inr (.inr t))))

/-- The complete tape is forwarded by wiring from the already computed root state. -/
theorem forwardRoot_size : (forwardRoot (OldTape:=OldTape) (RootTape:=RootTape) post).size = post.size := by
  simp [forwardRoot]

variable (x : Fin k × (X ⊕ OldTape) → Bool) (y : Y ⊕ RootTape → Bool)

/-- The computed geometry and widths use the original return's input fields. -/
theorem forwardRoot_post (z : Z) : (forwardRoot post).eval (Sum.elim x y) (.inl z) =
    post.eval (Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl)) z := by
  have eqn : (Frame.initial (Sum.map (fun a : Fin k × X => (a.1,.inl a.2)) (Sum.inl : Y → Y ⊕ RootTape))).eval
      (Sum.elim x y) = Sum.elim (fun i => x (i.1,.inl i.2)) (y ∘ Sum.inl) := by
    funext a; cases a <;> simp
  simp [forwardRoot,eqn]

/-- Every owner, enable, and scalar pin is read from the attained root with the very same index. -/
theorem forwardRoot_tape (j : RootTape) : (forwardRoot post).eval (Sum.elim x y) (.inr j) = y (.inr j) := by
  simp [forwardRoot]

end Packing.Inherited.FrozenTape.ProgramSchemas

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Inherited FrozenTape
open ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)
local notation3 "outer" => ProgramSchemas.outerPins S start w base
local notation3 "stage" => ProgramSchemas.stagePins S start w base t
local notation3 "counts" => Count S start t (fun _ => w)

/-- The actual selected post-frame, preserving the cumulative root schema through the outer return. -/
noncomputable def tapePost : Frame ((Fin (fan S) × outer t) ⊕ stage S.rounds) (outer (t+1)) :=
  forwardRoot (C.atLevel t ht).widthPost

/-- The cost of the complete terminal return is just the existing minimizing geometry pass. -/
theorem tapePost_size : (tapePost C base t ht).size = (C.atLevel t ht).post.size :=
  (forwardRoot_size _).trans (C.atLevel t ht).widthPost_size

variable (pre : Frame (Fin (fan S) × ProgramSchemas.outerPins S start w base t)
      (Fin (fan S) × ProgramSchemas.stagePins S start w base t 0))
    (nodes : Steps S.fanIn S.rounds (ProgramSchemas.stagePins S start w base t) (Count S start t (fun _ => w)))

/-- The batched preparation on all real outer children and the complete inner tree run on the
same histogram. The return then keeps the root tape of this actual epoch. -/
noncomputable def tapeStep : Frame ((Fin (fan S) × outer t) ⊕ Slot S.fanIn counts S.rounds) (Result (outer (t+1))) :=
  wrappedEpoch (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)

/-- The actual gate lists of the three passes, with zero overhead for passing immutable records. -/
theorem tapeStep_size :
    (tapeStep C base t ht pre nodes).size = pre.size + (flatEpoch nodes).size + (C.atLevel t ht).post.size :=
  (wrappedEpoch_size (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t) (V := outer (t+1))
    (W := ProgramSchemas.stagePins S start w base t) (G := counts) pre nodes (tapePost C base t ht)).trans (congrArg (_+·) (tapePost_size C base t ht))

variable (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (guess : Slot S.fanIn (Count S start t (fun _ => w)) S.rounds → Bool)

/-- Every public tape pin of the saved boundary is the same pin of the chosen inner root. -/
theorem tapeStep_read (i : FrozenTape.Pins (ProgramSchemas.epoch S start w base (t+1)).Rows
    (ProgramSchemas.epoch S start w base (t+1)).Payload w) :
    (tapeStep C base t ht pre nodes).eval (Sum.elim x guess) (.inl (.inr i)) =
      (flatEpoch nodes).eval (Sum.elim (pre.eval x) guess) (.inl (.inr i)) := by
  have read := congrFun (wrappedEpoch_state (k := S.fanIn) (b := S.rounds) (X := Fin (fan S) × outer t)
    (V := outer (t+1)) (W := ProgramSchemas.stagePins S start w base t) (G := counts)
    pre nodes (tapePost C base t ht) x guess) (.inr i)
  exact read.trans (forwardRoot_tape _ _ _ _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenHistoryBudget
section
/-! # The complete public tree including frozen records, widths and histogram words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open Inherited FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "word" => 60*logWidth r n
local notation3 "tiles" => CoverScale.sites (Cube D) start

/-- Per-rectangle charges of the actual additional frozen-tape and work/extent
gates. The fixed multiple of the original selected pass allows reading its
old-only population table, routing and saved geometry on this same node. -/
structure TapeCosts {σ : Type} [Fintype σ] (multiplier C exponent : ℕ)
    (R : Compiled bits deep budget cap word) (base : Format)
    (f : Frame σ (outerPins S start word base 0))
    (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start word base t)
      (Fin (fan S) × stagePins S start word base t 0))
    (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start word base t) (Count S start t (fun _ => word))) : Prop where
  /-- The original grouped grid, its two width fields and its immutable birth records. -/
  leaf : f.size+1 ≤ rowWork C tiles (logWidth r n) exponent (bottom (D:=D) start)
  /-- Full batched subdivisions, owner translations and added relay rows. -/
  subdivision : ∀ t ht, (pre t ht).size ≤ multiplier*(R.machine t ht).pre.size+
    rowWork C tiles (logWidth r n) exponent (boundaryShape S start t)
  /-- Actual selected branch on the same pins, including all chronology, delivery and width updates. -/
  round : ∀ t ht i (hi : i<S.rounds), (nodes t ht i hi).size+(2*S.fanIn+4) ≤
    multiplier*((R.machine t ht).step i hi).size+
      rowWork C tiles (logWidth r n) exponent ((before S start t i).parallel S.fanIn)

private theorem work_mono {c c' u u' V L : ℕ} (shape : Shape)
    (hc : c≤c') (hu : u≤u') (hL : 1≤L) : rowWork c V L u shape ≤ rowWork c' V L u' shape :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_right hL hu)

private theorem add_work {k c f u v U V L : ℕ} (shape : Shape) (hu : u≤U) (hv : v≤U) (hL : 1≤L) :
    k*rowWork c V L u shape+rowWork f V L v shape ≤ rowWork (k*c+f) V L U shape := by
  have a := work_mono (V:=V) (L:=L) shape (le_refl c) hu hL
  have b := work_mono (V:=V) (L:=L) shape (le_refl f) hv hL
  exact (Nat.add_le_add (Nat.mul_le_mul_left k a) b).trans_eq (by unfold rowWork; ring)

variable (S) (A a B b J j multiplier fresh extra Q : ℕ)

set_option maxHeartbeats 1500000 in
/-- The complete augmented computation has the same guessed count pins as the
physical source. Each stage reads the public frozen chronology from its actual
predecessors. The seam forwards the root tape without another computation. -/
theorem eventually_tape_budget {p x : ℕ} (scales : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Type) [Fintype P] (bits : P → ℕ) (deep : S.floor+1+S.drop*T ≤ start)
        (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine → ∀ (base : Format) {σ : Type} [Fintype σ]
        (f : Frame σ (outerPins S start w base 0))
        (pre : ∀ t, t<T → Frame (Fin (fan S) × outerPins S start w base t) (Fin (fan S) × stagePins S start w base t 0))
        (nodes : ∀ t, t<T → Steps S.fanIn S.rounds (stagePins S start w base t) (Count S start t (fun _ => w))),
        TapeCosts (r:=r) (n:=n) multiplier fresh extra R base f pre nodes →
        ((Q*(compile (fun t ht => R.tapeStep base t ht (pre t ht) (nodes t ht)) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,bounds⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a B b (fan S)
  let c := H+J+(multiplier*H+fresh)+(multiplier*J+fresh)
  let exp := max extra (max h j)
  obtain ⟨ω,hω,fold⟩ := eventually_schedule_history S scales c exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [fold,eventually_boundaries S scales,eventually_ge_atTop 1] with n sum available hn
  intro r hr room T start w P fp bits deep budget cap R original base σ _ f pre nodes measured
  let L := logWidth r n
  let V := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1≤logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hx : extra≤exp := le_max_left ..
  have hh : h≤exp := (le_max_left h j).trans (le_max_right ..)
  have hj : j≤exp := (le_max_right h j).trans (le_max_right ..)
  apply sum r hr room σ (outerPins S start w base) (stagePins S start w base) (fun t => Count S start t (fun _ => w))
    f nodes pre (fun t ht => R.tapePost base t ht)
  constructor
  · exact measured.leaf.trans (work_mono _ (by dsimp [c]; omega) hx hL)
  · intro t ht
    let shape := boundaryShape S start t
    have high : S.high (offset S start t) ≤ start+1 := by rw [(levels S deep ht).2.2]; dsimp [EnrichedOuter.depth]; omega
    have preRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 t ht.le) high le_rfl).1
    have preSize := (original.subdivision t ht).trans preRaw
    have total := (measured.subdivision t ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier preSize) _)
    exact total.trans ((add_work shape hh hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL))
  · intro t ht
    let shape := boundaryShape S start (t+1)
    have low : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have postRaw := (bounds (r:=r) (n:=n) (z:=start+1) shape hr hn ((available r hr).1 (t+1) ht) low le_rfl).2
    rw [R.tapePost_size]
    exact (original.terminal t ht).trans (postRaw.trans (work_mono shape (by dsimp [c]; omega) hh hL))
  · intro t ht i hi
    let shape := (before S start t i).parallel S.fanIn
    have old : ((R.machine t ht).step i hi).size ≤ rowWork J V L j shape :=
      (Nat.le_add_right _ _).trans (original.round t ht i hi)
    have sum' := (measured.round t ht i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul_left multiplier old) _)
    exact ⟨sum'.trans ((add_work shape hj hx hL).trans (work_mono shape (by dsimp [c]; omega) le_rfl hL)),
      (original.counts t ht i hi).trans (work_mono shape (by dsimp [c]; omega) hj hL)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedPrivateFieldRows
section
/-! # Coherent private field rows on the selected machine at every outer level

The repeated flattening of the public inner copy-and-port rectangle defines
the outer port numbering. Each active selected compilation supplies the
actual subdivision, stage and terminal sparse cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Public outer port capacity, growing by precisely the inner copy fan at each level. -/
def portCapacity (base : ℕ) : ℕ → ℕ
  | 0 => base
  | t+1 => Parallel.nestedCapacity S.fanIn (portCapacity base t) S.rounds

/-- Public outer ports obtained by flattening the genuine nested-copy names. -/
def privatePorts {P : Type} {np : ℕ} (leaf : P ↪ Fin np) :
    (t : ℕ) → Port (fan S) P t ↪ Fin (portCapacity S np t)
  | 0 => leaf
  | t+1 => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn (privatePorts leaf t) S.rounds)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

/-- The actual site/cable/port metadata used by the complete selected machine's private tapes. -/
noncomputable def Compiled.privateSiteRows (t : ℕ) (ht : t<T) : (C.machine t ht).F.SiteRows :=
  (C.atLevel t ht).program.privateSiteRows (privatePorts S leaf t) (seeds t)

/-- No cable or port naming hypothesis is required of the selected physical machine. -/
noncomputable def Compiled.privateFieldRows (t : ℕ) (ht : t<T) :
    (C.machine t ht).FieldRows (C.privateSiteRows leaf seeds t ht) (privatePorts S leaf t) (privatePorts S leaf (t+1)) :=
  (C.atLevel t ht).fieldRows (privatePorts S leaf t) (seeds t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedPortHeaders
section
/-! # Grouped exterior-port headers in the named replay

The private program uses the nested public port injection at each combining
stage. Its numerical header is the work-width compiler's static port path.
The formulas below connect the exact same public names to the original
port row and the successive site-rectangle offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The stage's grouped headers indexed by the very same copy-and-port
rectangle used to replay the persistent site programs. -/
def Ports.nested {np : ℕ} (p : Ports np) (k : ℕ) (V : ℕ → ℕ) : (j : ℕ) → Ports (Parallel.nestedCapacity k np j)
  | 0 => p
  | j+1 => (p.nested k V j).parallel k (V j)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- One actual attachment pointer, expressed solely in terms of its original
group and the rectangle displacements along its copy address. -/
theorem Ports.nested_host (j : ℕ) (z : Port k P j) :
    (p.nested k V j).host (Parallel.nestedPorts k leaf j z) =
      flatOffset (fun i a => a.val*V i) j (portEquiv k P j z).1 + p.host (leaf (portEquiv k P j z).2) := by
  induction j with
  | zero => exact (Nat.zero_add _).symm
  | succ j ih =>
    rcases z with ⟨a,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (a,Parallel.nestedPorts k leaf j z)
    rw [portEquiv_succ,flatOffset_succ]
    change (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).1.val * V j +
      (p.nested k V j).host (finProdFinEquiv.symm (finProdFinEquiv (a,Parallel.nestedPorts k leaf j z))).2 = _
    rw [pair,ih,Nat.add_assoc]

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

/-- There is one header per grouped argument slot in each leaf. -/
theorem nested_count (k np j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ]; ac_rfl

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

/-- Grouped port header on the public boundary of each outer epoch. The
terminal flattening relabels ports, retaining their compiled numerical slots. -/
noncomputable def Ports.outer {np : ℕ} (p : Ports np) (S : SiteSchedule e) (start : ℕ) : (t : ℕ) → Ports (SelectedSchedule.portCapacity S np t)
  | 0 => p
  | t+1 => (p.outer S start t).nested S.fanIn (fun j => (SelectedSchedule.before S start t j).sites) S.rounds

/-- Physical row of an original argument at the outer boundary. -/
theorem Ports.outer_host (t : ℕ) (z : Port (fan S) P t) :
    (p.outer S start t).host (SelectedSchedule.privatePorts S leaf t z) =
      flatOffset (compiledOffset S start) t (portEquiv (fan S) P t z).1 +
        p.host (leaf (portEquiv (fan S) P t z).2) := by
  induction t with
  | zero => exact (Nat.zero_add _).symm
  | succ t ih =>
    rcases z with ⟨i,z⟩
    let pr := SelectedSchedule.privatePorts S leaf t
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,z)
    have ha := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).apply_symm_apply (i,z)
    have h := (p.outer S start t).nested_host pr S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,z) from ha] at h
    rw [portEquiv_succ,flatOffset_succ]
    exact h.trans ((congrArg (compiledOffset S start t i + ·) (ih z)).trans (Nat.add_assoc ..).symm)

/-- Complete width receipt at every outer boundary. -/
theorem Ports.outer_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (t : ℕ) :
    (PortTable.mk _ (SelectedSchedule.privatePorts S leaf t) (p.outer S start t)).Widths (Shortening.Adaptive.width bits (fan S) t) w := by
  induction t with
  | zero => exact small
  | succ t ih =>
    exact ((p.outer S start t).nested_widths (SelectedSchedule.privatePorts S leaf t) S.fanIn
      (fun j => (SelectedSchedule.before S start t j).sites) ih S.rounds).flatten

/-- Count grouped headers in an entire outer tree and an additional partial inner tree. -/
theorem path_count (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (SelectedSchedule.portCapacity S np t) j = S.fanIn^j * ((fan S)^t*np) := by
  have total (u : ℕ) : SelectedSchedule.portCapacity S np u = (fan S)^u*np := by
    induction u with
    | zero => simp [SelectedSchedule.portCapacity]
    | succ u ih => rw [SelectedSchedule.portCapacity,nested_count,ih,pow_succ]; dsimp only [fan]; ac_rfl
  rw [nested_count,total]

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepHeader
section
/-! # Reindexing the native outer port header to the selected epoch's input rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {start : ℕ} (t : ℕ)

/-- Reindex a static port table along equality of its actual capacities. -/
def castHeader {n n' : ℕ} (h : n=n') (p : WorkWords.Ports n) : WorkWords.Ports n' :=
  ⟨p.host ∘ Fin.cast h.symm,p.width ∘ Fin.cast h.symm⟩

/-- Reindexing preserves every named attachment and every public width. -/
theorem castHeader_reads {n n' d v : ℕ} {A : Type} {a : A → ℕ} (N : Network d A a)
    (site : N.Site ↪ Fin v) (port : A ↪ Fin n) (h : n=n') (p : WorkWords.Ports n)
    (read : p.Reads N site port) : (castHeader h p).Reads N site (port.trans (finCongr h).toEmbedding) := by
  subst n'; exact read

/-- The named replay's port count agrees with the full port rectangle at the epoch's input. -/
theorem input_port_count :
    portCapacity S (CoverScale.sites (Cube D) start) t = portSlots S start t 0 :=
  path_count S t 0

/-- The machine's actual recursively flattened header presented on the fixed tape's index type. -/
noncomputable def prepHeader (p : WorkWords.Ports (CoverScale.sites (Cube D) start)) : WorkWords.Ports (portSlots S start t 0) :=
  castHeader (input_port_count (S := S) (start := start) t) (p.outer S start t)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkOuterPorts
section
/-! # Preserving a grouped exterior-port directory through the minimizing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (q : A.epoch.F.Hist (A.epoch.run c).flat)
    (p : WorkWords.Ports np) (ports : Port S.fanIn (Port (fan S) P t) S.rounds ↪ Fin np)

local notation3 (prettyPrint := false) "R" => A.returned c
local notation3 (prettyPrint := false) "root" => (R).run.root q

/-- The grouped width and attachment directory of the final named inner state is the
directory of the flattened outer state, with the ports enumerated by their original leaves. -/
theorem widthReturn_ports
    (read : p.Reads (root).val.placed.pack.layout (root).val.names.sites ports) :
    p.Reads (A.epoch.term c q).val.pack.layout (A.epoch.term c q).val.rows.site (Flat.portRows S.rounds ports) := by
  have flat := p.flatten (root).val.placed.pack (root).val.names.sites ports read
  refine ⟨fun z => ?_,flat.size,flat.hole⟩
  exact (flat.attach z).trans ((R).rows_attach q z).symm

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCandidatePortNames
section
/-! # Original private incidence rows in the finite candidate's flattened terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Shortening.Adaptive Packing Inherited EnrichedOuter

private theorem nestedPort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (k j : ℕ) (p : Port k P j) :
    let z := portEquiv k P j p
    (Parallel.nestedPorts k leaf j p).val = z.1.val*np+(leaf z.2).val := by
  induction j with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ j ih =>
    obtain ⟨a,p⟩ := p
    change (Parallel.nestedPorts k leaf j p).val + Parallel.nestedCapacity k np j * a.val = _
    rw [ih,WorkWords.nested_count,portEquiv_succ,copyIndex_val]
    ring

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem privatePort_val {P : Type} {np : ℕ} (leaf : P ↪ Fin np) (t : ℕ) (p : Port (fan S) P t) :
    let z := portEquiv (fan S) P t p
    (privatePorts S leaf t p).val = z.1.val*np+(leaf z.2).val := by
  induction t with
  | zero =>
    change (leaf p).val = 0 * np + (leaf p).val
    simp
  | succ t ih =>
    obtain ⟨i,p⟩ := p
    let a := (portEquiv S.fanIn (Port (fan S) P t) S.rounds).symm (i,p)
    have h := nestedPort_val (privatePorts S leaf t) S.fanIn S.rounds a
    rw [show portEquiv S.fanIn (Port (fan S) P t) S.rounds a = (i,p) from Equiv.apply_symm_apply _ _] at h
    have cap : portCapacity S np t = (fan S)^t*np := by
      simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using WorkWords.path_count (np := np) S t 0
    refine h.trans ?_
    rw [ih,cap,portEquiv_succ,copyIndex_val]
    ring

/-- The physical port directory used by the inherited private evaluator
of the selected program on its true flattened terminal. -/
def fieldIncomingPorts (tiles t : ℕ) :=
  Flat.portRows t (privatePorts S (Function.Embedding.refl (Fin tiles)) t)

/-- The numerical input ordinals of the inherited evaluator agree with
the row-major port IDs used by the native geometry exporter. -/
theorem fieldIncomingPorts_val (tiles t : ℕ) (z : Fin ((fan S)^t) × Fin tiles) :
    (fieldIncomingPorts S tiles t z).val = (finProdFinEquiv z).val := by
  have h := privatePort_val S (Function.Embedding.refl (Fin tiles)) t ((portEquiv (fan S) (Fin tiles) t).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (by change z.1.val * tiles + z.2.val = z.2.val + tiles * z.1.val; ac_rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGroupedPortFrame
section
/-! # The literal bit frame of the grouped exterior-port header

The two static words of each argument slot share the same two Boolean
constant gates. The wire count depends on the number of grouped tile
arguments, even when a group holds many private block copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

/-- Two fixed public word columns, selected from the common pair of constants. -/
noncomputable def Ports.frame (p : Ports np) (w : ℕ) (σ : Type*) [Fintype σ] :
    Frame σ (Fin np × Bool × Fin w) :=
  (constants σ).select fun z => constPins w (if z.2.1 then p.width z.1 else p.host z.1) z.2.2

/-- The whole rectangular port header shares two Boolean gates. -/
theorem Ports.frame_size : (p.frame w σ).size ≤ 2 := by
  rw [Ports.frame,Frame.select_size]
  exact constants_size σ

/-- Every fitted literal word evaluates to its designated natural number. -/
theorem Ports.frame_word (x : σ → Bool) (i : Fin np) (size : Bool)
    (fits : (if size then p.width i else p.host i) < 2^w) :
    value (fun j => (p.frame w σ).eval x (i,size,j)) = (if size then p.width i else p.host i) := by
  simp only [Ports.frame,Frame.select_eval]
  exact constPins_value x w _ fits

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

include reads vf wf in
/-- The executable bit frame represents the true occupied physical rows and
zero width at each unused argument slot. -/
theorem Ports.frame_reads :
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,false,j)) = (sites (N.attach a)).val) ∧
    (∀ a, value (fun j => (p.frame w σ).eval x (id a,true,j)) = bits a) ∧
    ∀ i ∉ Set.range id, value (fun j => (p.frame w σ).eval x (i,true,j)) = 0 := by
  refine ⟨fun a => ?_,fun a => (p.frame_word x (id a) true (wf _)).trans (reads.size a),
    fun i hi => (p.frame_word x i true (wf i)).trans (reads.hole i hi)⟩
  have fit : p.host (id a) < 2^w := (reads.attach a) ▸ (sites (N.attach a)).isLt.trans_le vf
  exact (p.frame_word x (id a) false fit).trans (reads.attach a)

/-- Tile-indexed exterior bank of the physical grouped grid. -/
def grouped (tiles extent : ℕ) : Ports tiles := ⟨Fin.val,fun _ => extent⟩

/-- Every base row is occupied by its own tile argument. -/
theorem grouped_widths (tiles extent : ℕ) (fit : extent < 2^w) :
    (PortTable.mk tiles (Function.Embedding.refl _) (grouped tiles extent)).Widths (fun _ => extent) w :=
  ⟨fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim,fun _ => fit⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
local notation "axes" => Fintype.card (Cube D)
local notation "tileN" => GridHosts.tileCount axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "word" => 60*TeamScales.logWidth r n

include plan in
/-- The accepted seed plan pays the actual grouped argument width. -/
theorem seed_widths :
    (PortTable.mk tileN (Function.Embedding.refl _) (grouped tileN extent)).Widths (fun _ => extent) word :=
  grouped_widths tileN extent ((Nat.mul_le_mul_left copies (DeckGrid.seed_capacity_le n r axes d).1).trans_lt plan.small)

/-- Every wire in the two-word frame is indexed by a grouped port slot and
one word bit. At every intermediate stage these slots fit its site rectangle. -/
theorem grouped_frame_card (t j : ℕ) :
    let rows := Parallel.nestedCapacity S.fanIn (portCapacity S (GridHosts.tileCount axes d) t) j
    Fintype.card (Fin rows × Bool × Fin w) = 2*rows*w ∧ rows ≤ (before S (d+1) t j).sites := by
  intro rows
  constructor
  · simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; ac_rfl
  · have size : GridHosts.tileCount axes d = CoverScale.sites (Cube D) (d+1) := by
      simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
    rw [show rows = S.fanIn^j*((fan S)^t*GridHosts.tileCount axes d) from path_count S t j,size]
    exact (FrozenTape.ports_fit S (d+1)).2 t j

/-- The published selector ranges bound the site pointer at every attained
intermediate stage, including the last dense save. -/
theorem path_sites_fit {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i))
    (j : ℕ) (hj : j ≤ S.rounds) : (before S start t j).sites ≤ 2^(60*TeamScales.logWidth r n) := by
  by_cases hi : j < S.rounds
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((ranges ⟨j,hi⟩).words.2.2.2.1)
  · obtain rfl : j = S.rounds := by omega
    exact (boundary_fits (S := S) ranges).2

open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)


/-- The real physical seed uses its own tile ordinal for every grouped
attachment, for every installed private table and initializer assignment. -/
theorem seed_header_reads
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (DeckGrid.seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool) :
    let a := seedState S G d order position copies table words
    (grouped tileN extent).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  exact ⟨fun z => ((seedState_rows S G d order position copies table words).1 z).symm,
    fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativePort
section
/-! # Physical numbering of the true grouped seed ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch TeamContraction Packing Shortening Shortening.PublicCapacity
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ}

/-- The original finite array has one grouped port per tile of the selected cover. -/
theorem seedPortCount (d : ℕ) : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (d+1) := by
  simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The initial cable directory and its logarithmic words fit at the actual
selected cover, uniformly in the number of teams. -/
theorem eventually_native_bottom_range {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let L := logWidth r n
      1≤L ∧ (boundaryShape S start 0).edges ≤ 2^(60*L) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr start L
  have log : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have pow : 2*n*r ≤ 2^L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have fit : r*n ≤ 2^(60*L) := (show r*n ≤ 2*n*r by nlinarith).trans
    (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨log,(show (boundaryShape S start 0).edges ≤ (boundaryShape S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCompiledScalars
section
/-! # Terminal scalar fields on the selected physical machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
  PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w)

/-- Every active epoch of the selected processor obtains its measurement from
the original installed normalized node and its actual input tuple. -/
theorem Compiled.machine_measures (t : ℕ) (ht : t<T) : (C.machine t ht).Measures :=
  fun i c => ((C.atLevel t ht).program.installed i c).measure

variable (leaf : P ↪ Fin np) (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- Raw local fields of the terminal private program using the selected machine's
native site, cable, and port numbering. The tile and scalar caps at the bottom
are the sole data-dependent premises. -/
theorem Compiled.terminalPrivatePrograms_localScalars (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

/-- The extent-sensitive finite-grid bottom invariant also gives the same terminal
word bound on the actual selected machine. -/
theorem Compiled.terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom C.machine.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q v).program.ScalarBound
      (max U₀ (coeff*(L+1))) :=
  C.machine.terminalPrivatePrograms_localScalars_of_extent (C.privateSiteRows leaf seeds) number bottom base hm C.machine_measures
    B U₀ hcap hbase q v

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWirePrivatePorts
section
/-! # Identifying the flattened private port rows in the retained-wire intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout L lane) Free Cable cw)
    (gw : U → ℕ) (owner : U → L.Site)
    {ae ap aq be bp : ℕ} (oldEdge : L.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (L.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Relabelling the port capacity by equality and preserving each actual row number
preserves the full old-to-new cable interval. -/
theorem wireInterval_ports (capacity : ap=aq) (same : ∀ z, (before z).val=(other z).val)
    (v : L.Site) (z : Incident L v) :
    wireInterval L lane B gw owner oldEdge before edge port v z =
      wireInterval L lane B gw owner oldEdge other edge port v z := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
