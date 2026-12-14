-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0209x4
import OAI.Fused.B0194x2
import OAI.Fused.B0022
import OAI.Fused.B0209x2
import OAI.Computability.BorderVNP.TeamMemoryCallback
import OAI.Fused.B0135
import Mathlib.Data.List.Forall2
import OAI.Fused.B0207x1
import OAI.Fused.B0161
import OAI.Fused.B0083
import OAI.Fused.B0197x0
import OAI.Fused.B0211
import OAI.Fused.B0210x2
import OAI.Fused.B0179
import OAI.Fused.B0216

-- SOURCE OAI.Computability.BorderVNP.ShortenStaticRowHoles
section
/-! # Reading unused positions in the three old-band rectangles

A public row is occupied exactly when its old cable exists and the band's
selection agrees with the rectangle. The padded presentation places every
other position at its reserved dummy site as a loop of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private def withinBand (row : Fin nEdges) (b : Band D) : Fin (nEdges*(2*D+1)) :=
  finProdFinEquiv (row, bandRow D b)

private theorem withinBand_eq {r r' : Fin nEdges} {b b' : Band D}
    (h : (withinBand r b).val = (withinBand r' b').val) : r = r' ∧ b = b' := by
  have hp := finProdFinEquiv.injective (Fin.ext h : withinBand r b = withinBand r' b')
  exact ⟨congrArg Prod.fst hp, (bandRow D).injective (congrArg Prod.snd hp)⟩

/-- Candidate public row for an old band. Kinds zero and one name its two
hooks, and kind two names its retained cable. -/
def bandCandidate (nSeeds : ℕ) (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    Fin (edgeCapacity e nEdges nSeeds) :=
  ⟨kind.val*(nEdges*(2*D+1)) + (withinBand row b).val, by
    have h := (withinBand row b).isLt
    have hk : kind.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) hk
    dsimp only [edgeCapacity]
    omega⟩

/-- The public candidate number uses only the old row, the band number and the fixed stride. -/
theorem bandCandidate_val (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    (bandCandidate e nSeeds kind row b).val =
      kind.val*(nEdges*(2*D+1)) + ((bandRow D b).val + (2*D+1)*row.val) := rfl

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The two hook names of every selected old band agree with their public candidates. -/
theorem hook_candidate (c : ↥((partition p.layout bin perm m).selected)) :
    edgeRows e p bin perm old seed (.inl (.inl c)) = bandCandidate e nSeeds 0 (old c.val.1) c.val.2 ∧
    edgeRows e p bin perm old seed (.inl (.inr c)) = bandCandidate e nSeeds 1 (old c.val.1) c.val.2 := by
  constructor <;> apply Fin.ext
  · simp only [bandCandidate, Fin.val_zero, zero_mul, zero_add]
    rfl
  · simp only [bandCandidate, Fin.val_one, one_mul]
    rfl

/-- Every unselected old band is named by its kind-two candidate. -/
theorem retained_candidate
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    edgeRows e p bin perm old seed (.inr (.inl c)) = bandCandidate e nSeeds 2 (old c.val.1) c.val.2 := by
  apply Fin.ext
  rw [retainedRow, bandCandidate_val]
  simp only [bandAddress]
  omega

omit [NeZero D] in
private theorem candidate_inj {k k' : Fin 3} {r r' : Fin nEdges} {b b' : Band D}
    (hc : bandCandidate e nSeeds k r b = bandCandidate e nSeeds k' r' b') :
    k = k' ∧ r = r' ∧ b = b' := by
  have hval := congrArg Fin.val hc
  change k.val*(nEdges*(2*D+1)) + (withinBand r b).val =
    k'.val*(nEdges*(2*D+1)) + (withinBand r' b').val at hval
  have h := (withinBand r b).isLt
  have h' := (withinBand r' b').isLt
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;> simp_all <;> omega
  subst k'
  exact ⟨rfl, withinBand_eq (Nat.add_left_cancel hval)⟩

/-- Occupancy of all three static rectangles, including old row names that
have no cable. The selected bands appear only in kinds zero and one. -/
theorem bandCandidate_mem_iff (k : Fin 3) (r : Fin nEdges) (b : Band D) :
    bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) ↔
      ∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2) := by
  constructor
  · rintro ⟨(u|u),hu⟩
    · rcases u with c | c
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).1.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).2.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
    · rcases u with c | ⟨a,c⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((retained_candidate e p bin perm old seed c).symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_false c.property (by decide)⟩
      · have hx := congrArg Fin.val hu
        rw [bankRow] at hx
        change _ = k.val*(nEdges*(2*D+1)) + (withinBand r b).val at hx
        have hr := (withinBand r b).isLt
        have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) (show k.val ≤ 2 by omega)
        omega
  · rintro ⟨c,rfl,hc⟩
    fin_cases k
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inl v),(hook_candidate e p bin perm old seed v).1⟩
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inr v),(hook_candidate e p bin perm old seed v).2⟩
    · let v : {z : (layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} :=
        ⟨(c,b),fun h => (by decide : ¬(2 : Fin 3).val < 2) (hc.mp h)⟩
      exact ⟨.inr (.inl v),retained_candidate e p bin perm old seed v⟩

/-- A missing input cable leaves all three candidate rectangles unoccupied. -/
theorem bandCandidate_missing (k : Fin 3) (r : Fin nEdges) (b : Band D) (hr : r ∉ Set.range old) :
    bandCandidate e nSeeds k r b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨c,hc,_⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp h
  exact hr ⟨c,hc⟩

/-- At an occupied old row, a rectangle of the wrong kind stays empty. -/
theorem bandCandidate_wrong_kind (k : Fin 3) (c : p.layout.Edge) (b : Band D)
    (wrong : ¬((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    bandCandidate e nSeeds k (old c) b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨u,hu,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k (old c) b).mp h
  exact wrong (old.injective hu ▸ hkind)

/-- The real padded output gives dummy endpoints and width zero exactly as
required when the old row is missing or its band belongs in another rectangle. -/
theorem bandCandidate_hole (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
    (k : Fin 3) (r : Fin nEdges) (b : Band D)
    (hole : ¬∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    let N := (output e p bin perm positive first q).layout
    let L := Packing.Names.layout N (outputRows e p bin perm positive first q old seed) dummy
    let i := Packing.Names.rowSlot (bandCandidate e nSeeds k r b)
    L.src i = dummy i ∧ L.dst i = dummy i ∧ L.width i = 0 :=
  Packing.Names.unused_row (output e p bin perm positive first q).layout
    (outputRows e p bin perm positive first q old seed) dummy (bandCandidate e nSeeds k r b)
    (fun h => hole ((bandCandidate_mem_iff e p bin perm old seed k r b).mp h))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenHookCellBank
section
/-!
# Hook equality records in the concrete compact cell bank

At either end of a hook, one equality record reads the appropriate slice of
that fine site's staging area and the actual physical wire. An internal
wire reads its canonical shared guess; a crossing wire reads the cell's
supplied endpoint word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing CellSparse

/-- Relative start in the old site or the crossing-terminal staging word. -/
def CutDescriptor.stageOffset (d : CutDescriptor) (oldEnd : Bool) : ℕ :=
  if oldEnd then d.localStart else d.ordinal

variable {D edges ports sites : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (L : Network D P bits)
variable {C : Type} (cell : L.Site → C) (c : C) (edgeID : L.Edge ↪ Fin edges) (portID : P ↪ Fin ports)
variable (siteID : L.Site ↪ Fin sites) (aux : L.Site → ℕ)
variable (v : {v : L.Site // cell v = c}) (wire : {e : L.Edge // L.src e = v.val ∨ L.dst e = v.val})

/-- One fine site's staged word and its incident hook are tied inside the same cell's bank. -/
noncomputable def stagedHookRecord (d : CutDescriptor) (oldEnd : Bool) (base : ℕ) : Record :=
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  d.hookRow oldEnd 1 stage canonical

/-- Exact sparse-record semantics on the three physical stack blocks, for both fine ends
and both internal and crossing physical hook cables. -/
theorem stagedHookRecord_valid (d : CutDescriptor) (oldEnd : Bool) (base : ℕ)
    (hw : L.width wire.val = d.span) (hroom : base + d.stageOffset oldEnd + d.span ≤ aux v.val)
    (boxes : List (List Factor)) (guessed : Fin (CellAddresses.guessedSize L cell c) → Bool)
    (staged : Fin (CellAddresses.siteSize L cell c aux) → Bool)
    (supplied : Fin (CellAddresses.suppliedSize L cell c) → Bool) :
    (stagedHookRecord L cell c edgeID portID siteID aux v wire d oldEnd base).Valid boxes
      (lookup (CellAddresses.bank L cell c aux guessed staged supplied)) ↔
    ∀ i : Fin d.span, CellAddresses.siteWords L cell c siteID aux staged v
        ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
  let read := lookup (CellAddresses.bank L cell c aux guessed staged supplied)
  let stage : Port := ⟨CellAddresses.siteBase L cell c siteID aux v + base,0,1⟩
  let canonical : Port := ⟨CellAddresses.wireBase L cell c edgeID portID aux v wire,0,1⟩
  let sp := if oldEnd then d.oldPort stage else d.terminalPort stage
  have hs (i : Fin d.span) : read (sp.atBit 0 i.val) =
      CellAddresses.siteWords L cell c siteID aux staged v ⟨base + d.stageOffset oldEnd + i.val,by omega⟩ := by
    have he : sp.atBit 0 i.val = CellAddresses.siteBase L cell c siteID aux v + (base + d.stageOffset oldEnd + i.val) := by
      cases oldEnd <;> simp [sp,stage,CutDescriptor.oldPort,CutDescriptor.terminalPort,
        CutDescriptor.slice,CutDescriptor.stageOffset,Port.atBit,Nat.add_assoc]
    rw [he]
    exact CellAddresses.site_at L cell c aux siteID guessed staged supplied v ⟨base + d.stageOffset oldEnd + i.val, by omega⟩
  have hd (i : Fin d.span) : read (canonical.atBit 0 i.val) =
      (CellAddresses.wire L cell c edgeID portID v wire (Fin.cast hw.symm i)).elim guessed supplied := by
    have he : canonical.atBit 0 i.val = CellAddresses.wireBase L cell c edgeID portID aux v wire + i.val := by
      simp [canonical,Port.atBit]
    rw [he]
    exact CellAddresses.wire_at L cell c edgeID portID aux guessed staged supplied v wire (Fin.cast hw.symm i)
  change (∀ copy < 1, ∀ i < d.span, read (sp.atBit copy i) = read (canonical.atBit copy i)) ↔ _
  constructor
  · intro h i
    exact (hs i).symm.trans ((h 0 Nat.zero_lt_one i.val i.isLt).trans (hd i))
  · intro h copy hc i hi
    obtain rfl : copy = 0 := by omega
    exact (hs ⟨i,hi⟩).trans ((h ⟨i,hi⟩).trans (hd ⟨i,hi⟩).symm)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPhysicalHookBank
section
/-!
# The two local staging checks on every sewn seed hook

The old end and inserted terminal are addressed separately in their own
cells. The layout supplies the physical hook and the proven split width,
so the local sparse record needs only the site's staging-word base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep Packing CellSparse

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ)

/-- Site receiving one of the two local checks on an incident wire. -/
def incidentSite {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) : N.Site :=
  if oldEnd then N.src z else N.dst z

/-- The named physical wire at its chosen incident site. -/
def incidentWire {H : Type} {b : H → ℕ} (N : Network D H b) (z : N.Edge) (oldEnd : Bool) :
    {u : N.Edge // N.src u = incidentSite N z oldEnd ∨ N.dst u = incidentSite N z oldEnd} :=
  ⟨z,by cases oldEnd <;> simp [incidentSite]⟩

/-- Reading either endpoint's record in the compact cell stack is exactly its site staging
read equated to the guessed or supplied physical hook word. Width comes from the actual
sorted allocator; each endpoint uses its own cell and its own stage base. -/
theorem physicalHookRecord_valid (a : A) (d : Fin D)
    (u : {u : p.layout.Edge // bin u = some (perm d a)}) (source oldEnd : Bool)
    {C : Type} (cell : SiteShape e p A → C) {ns ne np : ℕ}
    (siteID : SiteShape e p A ↪ Fin ns) (edgeID : EdgeShape e p bin perm ↪ Fin ne) (portID : P ↪ Fin np)
    (aux : SiteShape e p A → ℕ) (base : ℕ) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d u source
    let v := incidentSite L z oldEnd
    let c := cell v
    let desc := descriptor p.layout bin perm m binName u (some (d,true))
    let hwidth := (hook_fields e p bin perm positive first q binName a d u source).2.2
    ∀ (room : base + desc.stageOffset oldEnd + desc.span ≤ aux v) (boxes : List (List Factor))
      (g : Fin (CellAddresses.guessedSize L cell c) → Bool) (s : Fin (CellAddresses.siteSize L cell c aux) → Bool)
      (x : Fin (CellAddresses.suppliedSize L cell c) → Bool),
      (stagedHookRecord L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd) desc oldEnd base).Valid
        boxes (lookup (CellAddresses.bank L cell c aux g s x)) ↔
      ∀ i : Fin desc.span, CellAddresses.siteWords L cell c siteID aux s ⟨v,rfl⟩
        ⟨base + desc.stageOffset oldEnd + i.val,(Nat.add_lt_add_left i.isLt _).trans_le room⟩ =
        (CellAddresses.wire L cell c edgeID portID ⟨v,rfl⟩ (incidentWire L z oldEnd)
          (Fin.cast hwidth.symm i)).elim g x := by
  intro L z v c desc hw room boxes g s x
  exact stagedHookRecord_valid L cell c edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire L z oldEnd)
    desc oldEnd base hw room boxes g s x

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteView
section
/-! # Physical word views at the two ends of a sewn cable

Each cell supplies its internal guesses, staging bits and received words. Reading
the packed port at either end gives the corresponding site-local physical
assignment at the same cable lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing CellSparse Shortening.StaticRows
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → C)
variable (aux : N.Site → ℕ)

/-- The three blocks of the arbitrary bit assignment in each owning cell. -/
structure CellBanks where
  /-- Internal cable bits are guessed once per cell. -/
  guessed : ∀ c, Fin (CellAddresses.guessedSize N cell c) → Bool
  /-- Auxiliary words reserved for all sites in the cell. -/
  staged : ∀ c, Fin (CellAddresses.siteSize N cell c aux) → Bool
  /-- Endpoint and exterior data supplied to the owning cell. -/
  supplied : ∀ c, Fin (CellAddresses.suppliedSize N cell c) → Bool

variable {N cell aux} (W : CellBanks N cell aux) {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The bank queried by a sparse record at a fine site. -/
noncomputable def CellBanks.read (v : N.Site) : ℕ → Bool :=
  let c := cell v
  lookup (CellAddresses.bank N cell c aux (W.guessed c) (W.staged c) (W.supplied c))

/-- The complete assignment obtained by extending the site's local physical wire values. -/
noncomputable def CellBanks.wires (v : N.Site) : N.Assignment :=
  let c := cell v
  CellAddresses.assignment N cell c edgeID portID (W.guessed c) (W.supplied c)

variable (N cell aux)

/-- The actual cable word base at the named source or destination. -/
noncomputable def cableBase (z : N.Edge) (src : Bool) : ℕ :=
  let v := incidentSite N z src
  CellAddresses.wireBase N cell (cell v) edgeID portID aux ⟨v,rfl⟩ (incidentWire N z src)

/-- The canonical contiguous bit at either end is precisely the chosen physical
assignment. Self-loops share their one guessed cable word. -/
theorem cable_read (z : N.Edge) (src : Bool) (k : Fin (N.width z)) :
    W.read (incidentSite N z src) (cableBase N cell aux edgeID portID z src+k.val) =
      W.wires edgeID portID (incidentSite N z src) z k := by
  let v := incidentSite N z src
  exact CellAddresses.assignment_at N cell (cell v) edgeID portID aux (W.guessed _) (W.staged _) (W.supplied _)
    ⟨v,rfl⟩ (incidentWire N z src) k

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPublicStartup
section
/-! # Public RAM registers from the remaining literal bits

The retained physical start-address word has one extra high bit for the paired sorting
records. The startup measures that word and drops one width marker before decoding the
public register bank. The rest of the literal remains available to the routing parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

/-- Existing entry workspace and the logical public operand workspace. -/
abbrev Port (k : ℕ) := TeamTapeInput.Entry.Port ⊕ TeamPublicWords.Port k

private abbrev peek : Port k := .inl (.inl (.peek .input))
private abbrev start : Port k := .inl (.inr .start)
private abbrev width : Port k := .inr .width
private abbrev tmp : Port k := .inr .tmp

/-- The logical public-word reader consumes the literal remainder. -/
def readPort : TeamPublicWords.Port k → Port k
  | .input => peek
  | p => .inr p

private theorem read_injective : Function.Injective (readPort (k := k)) := by
  intro a b h; cases a <;> cases b <;> simp_all [readPort]

private def removeMarker : FiniteRoutine (Port k) :=
  FiniteRoutine.ofRoutine (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret)

/-- Measure the retained physical address width and decode each fixed public register. -/
def program (k : ℕ) : FiniteRoutine (Port k) :=
  ((WordCopy.mapWord tmp width (fun _ => true) start).followedBy removeMarker).followedBy
    ((TeamPublicWords.program k).onPorts readPort)

/-- The output of the fixed physical public-operand loader. -/
def loaded (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .inl (.inl (.peek .input)) => tail
  | .inr .width => List.replicate w true
  | .inr (.pub i) => wordBits (pub i)
  | p => s p

/-- The loader reads its actual logical word width from the already decoded physical start
word. It consumes exactly the contiguous public fields and preserves the record buffer,
routing stream and all unrelated workspace. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hs : (s start).length = w+1) (hi : s peek = TeamPublicWords.bytes pub ++ tail)
    (hw : s width = []) (ht : s tmp = []) (hp : ∀ i, s (.inr (.pub i)) = []) :
    (program k).Runs ((5*(w+1)+2+2) + (k*(6*w+2)+1)) s (loaded s pub tail) := by
  let marked := Function.update s width (List.replicate (w+1) true)
  let ready := Function.update s width (List.replicate w true)
  have measure : (WordCopy.mapWord tmp width (fun _ => true) start).Runs (5*(w+1)+2) s marked := by
    simpa only [hs, hw, marked, List.map_const', List.reverse_replicate, List.append_nil] using
      WordCopy.mapWord_run tmp width (fun _ => true) (show (start : Port k) ≠ tmp from by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e) s ht
  have marker : marked width = true :: List.replicate w true := by simp [marked, List.replicate_succ]
  have one : (removeMarker (k := k)).Runs 2 marked ready := by
    change (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret).Runs 2 marked ready
    simpa only [marked, ready, Function.update_idem] using
      Routine.runs_popCase_true width (Routine.halt false) (Routine.halt false) Routine.ret marker
        (Routine.runs_ret (Function.update marked width (List.replicate w true)))
  let small := ready ∘ readPort
  have smallRun := TeamPublicWords.runs small pub tail (by simpa [small, ready, readPort] using hi)
    (by simp [small, ready, readPort]) (by simpa [small, ready, readPort] using ht)
    (fun i => by simpa [small, ready, readPort] using hp i)
  have read : ((TeamPublicWords.program k).onPorts readPort).Runs (k*(6*w+2)+1) ready (loaded s pub tail) := by
    apply (TeamPublicWords.program k).runs_onPorts_framed read_injective smallRun (fun _ => rfl)
    · intro p; cases p <;> simp [small, loaded, readPort, ready]
    · intro p h
      have hn := Ne.symm (h .input)
      have hwidth := Ne.symm (h .width)
      have hpub (i) := Ne.symm (h (.pub i))
      rcases p with p | p
      · rcases p with p | p
        · rcases p with p | p | _ | _ | _ <;> first | cases p <;> simp_all [readPort, loaded, ready, peek, width] | simp [loaded, ready]
        · rfl
      · cases p <;> simp_all [readPort, loaded, ready, peek, width]
  exact (measure.followedBy one).followedBy read

end TeamPublicStartup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamEventRecords
section
/-! # From physical callback rows to the chronological team transcript

The register interpreter chooses a list of old words for each event. Zipping this list
with its prescribed memory accesses reconstructs the four logical fields tested by the
global sorter. The same reconstruction applies across all instruction and block boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamEventRecords

open VPVNP RAMSerialization TeamRAM
open BurstRAM (Word Memory)
variable {w : ℕ}

/-- Reconstruct the four fields at an instruction from its chosen previous words. -/
def eventFields (t : ℕ) (e : Event w) : List (TeamRecords.Record (Word w)) :=
  List.zipWith TeamRecords.Access.record (e.action.accesses t) e.old

/-- Chronological concatenation of the fields produced at each charged instruction. -/
def historyFields : ℕ → List (Event w) → List (TeamRecords.Record (Word w))
  | _, [] => []
  | t, e :: es => eventFields t e ++ historyFields (t+(1+e.action.extra)) es

private theorem zip_old {α : Type*} (as : List (TeamRecords.Access α)) (vs : List α)
    (h : as.length = vs.length) :
    (as.zipWith TeamRecords.Access.record vs).map TeamRecords.Record.before = vs ∧
      TeamRecords.Matches as (as.zipWith TeamRecords.Access.record vs) := by
  induction as generalizing vs with
  | nil => have he := List.length_eq_zero_iff.mp h.symm; subst vs; exact ⟨rfl,.nil⟩
  | cons a as ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨ho,hm⟩ := ih vs (Nat.succ.inj h)
      exact ⟨congrArg (v :: ·) ho,.cons rfl hm⟩

/-- The number of probes specified by an action is independent of its starting clock. -/
theorem access_length (act : TeamTranscript.Action (Word w)) (t : ℕ) :
    (act.accesses t).length = match act with
      | .ordinary none => 0
      | .ordinary (some _) => 1
      | .burst _ q => q := by
  cases act with
  | ordinary v => cases v <;> rfl
  | burst a q =>
    change (TeamRecords.readBurst (Word := Word w) a t q).length = q
    induction q generalizing a t with
    | zero => rfl
    | succ q ih => exact congrArg (·+1) (ih (t+1) (a+1))

/-- Each locally executed instruction supplies exactly one previous word per access. -/
theorem arity_of_advance {S : Type*} (i : Instr w S) (e : Event w) (next : S)
    (act : i.action = some e.action) (go : i.advance e.choices e.old = some (next,e.sign))
    (t : ℕ) : (e.action.accesses t).length = e.old.length := by
  rcases e with ⟨ac,vs,bs,sg⟩
  cases i with
  | accept | reject => contradiction
  | call a q run nxt =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some ac at act
    split at act <;> try contradiction
    cases act
    change (if vs.length = q then (run vs bs).map _ else none) = some _ at go
    split at go <;> try contradiction
    rw [access_length]; exact ‹vs.length=q›.symm
  | localStep nxt sign | choose nxt | load a nxt | store a v nxt =>
    cases act
    cases vs with
    | nil => cases bs <;> first | rfl | contradiction
    | cons v vs =>
      cases bs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons b bs => cases bs <;> cases vs <;> first | rfl | contradiction

/-- Local register replay has the exact per-event word counts, including signed calls. -/
theorem arity_of_local {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (h : Local P s es) : ∀ e ∈ es, ∀ t, (e.action.accesses t).length = e.old.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    obtain ⟨act,next,go,rest⟩ := h
    intro f hf t
    rcases List.mem_cons.mp hf with rfl | hf
    · exact arity_of_advance _ _ _ act go t
    · exact ih rest _ hf t

/-- A physically reconstructed history satisfies both local field matching and the exact
segmentation and old-word readout required by the native RAM path predicate. -/
theorem history_spec (t : ℕ) (es : List (Event w))
    (arity : ∀ e ∈ es, ∀ i, (e.action.accesses i).length = e.old.length) :
    TeamRecords.Matches (TeamTranscript.probes Event.action t es) (historyFields t es) ∧
      Claims t es (historyFields t es) := by
  induction es generalizing t with
  | nil => exact ⟨.nil,rfl⟩
  | cons e es ih =>
    have hs := arity e (.head _) t
    obtain ⟨fields,matchHead⟩ := zip_old (e.action.accesses t) e.old hs
    obtain ⟨matchTail,claimsTail⟩ := ih (t+(1+e.action.extra))
      (fun x hx => arity x (List.mem_cons_of_mem _ hx))
    have hlen : (eventFields t e).length = (e.action.accesses t).length := matchHead.length_eq.symm
    refine ⟨List.rel_append matchHead matchTail, ?_⟩
    simpa only [Claims,historyFields,←hlen,List.take_left,List.drop_left] using And.intro (show (eventFields t e).map TeamRecords.Record.before = e.old from fields) claimsTail

private theorem zip_eq_of_matches {α : Type*} {as : List (TeamRecords.Access α)} {rs : List (TeamRecords.Record α)}
    (h : TeamRecords.Matches as rs) :
    as.zipWith TeamRecords.Access.record (rs.map TeamRecords.Record.before) = rs := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h.symm ih

/-- The matched, segmented chronological fields are uniquely reconstructed from the
actual instruction events, with no freedom in any sorting payload. -/
theorem history_eq_of_claims (t : ℕ) (es : List (Event w)) (rs : List (TeamRecords.Record (Word w)))
    (matchRows : TeamRecords.Matches (TeamTranscript.probes Event.action t es) rs)
    (claims : Claims t es rs) : historyFields t es = rs := by
  induction es generalizing t rs with
  | nil => exact claims.symm
  | cons e es ih =>
    let n := (e.action.accesses t).length
    obtain ⟨fields,rest⟩ := claims
    have h := List.forall₂_take n matchRows
    have h' := List.forall₂_drop n matchRows
    simp only [TeamTranscript.probes,n,List.take_left] at h
    simp only [TeamTranscript.probes,n,List.drop_left] at h'
    have one : eventFields t e = rs.take n := by
      unfold eventFields
      rw [← fields]
      exact zip_eq_of_matches h
    rw [historyFields,one,ih _ _ h' rest,List.take_append_drop]

/-- Exact chronological memory correctness of the reconstructed event fields. -/
theorem history_eq_transcript_iff {S : Type*} {P : S → Instr w S} {s : S} {es : List (Event w)}
    (localRun : Local P s es) (m : Memory w) (t : ℕ) :
    historyFields t es = TeamRecords.transcript m (TeamTranscript.probes Event.action t es) ↔ Correct m es := by
  have hc := (history_spec t es (arity_of_local localRun)).2
  rw [← claims_transcript_iff m t es]
  exact ⟨fun h => h ▸ hc, history_eq_of_claims t es _ (TeamRecords.matches_transcript ..)⟩

/-- Consecutive blocks reassemble at their charged global times, even if either block is
empty. The result is independent of where the legal handoffs were placed. -/
theorem history_append (t : ℕ) (xs ys : List (Event w)) :
    historyFields t (xs++ys) = historyFields t xs ++
      historyFields (t + RAMBuckets.cost (fun e => e.action.extra) xs) ys := by
  induction xs generalizing t with
  | nil => simp [historyFields,RAMBuckets.cost]
  | cons e es ih =>
    simp only [List.cons_append,historyFields,ih,RAMBuckets.cost,List.append_assoc]
    simp only [Nat.add_assoc]

/-- The logical burst fields are exactly the ones encoded by the physical iterator. -/
theorem burst_fields (a t : ℕ) (vs : List (Word w)) (bs : List Bool) (sg : Sign) :
    eventFields t ⟨.burst a vs.length,vs,bs,sg⟩ = TeamBurstProbe.claimed a t vs := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih => exact congrArg (⟨a,t,v,v⟩ :: ·) (ih (a+1) (t+1))

/-- Both real sorting slots produced by the physical ordinary load/store implement its
logical event, including the checked previous word on an overwrite. -/
theorem ordinary_decode {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    ((TeamMemoryCallback.pair op reg t old).map WordRecord.record) =
      ((eventFields t.val ⟨act,[old],bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  cases op <;> rfl

/-- The physical consecutive-read slots and the ordinary slots use precisely the same
reconstruction from event fields, with the common widened sorter representation. -/
theorem burst_decode (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (TeamBurstProbe.records a t vs).map WordRecord.record =
      ((eventFields t.val ⟨.burst a.val vs.length,vs,bs,sg⟩).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  rw [burst_fields]
  exact TeamBurstProbe.records_decode _ _ _ ha ht

/-- The physical read/write fields seen after deserializing the sorter's paired slots. -/
def physicalFields (t : ℕ) (e : Event w) : List (RAMMemory.Record (Word (w+1))) :=
  ((eventFields t e).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair

private def pack (x : RAMMemory.Record (Word w)) : WordRecord w :=
  ⟨x.kind, Fin.ofNat (2^w) x.address, x.value, Fin.ofNat (2^w) x.startCost, Fin.ofNat (2^w) x.ordinal⟩

private theorem pack_record (r : WordRecord w) : pack r.record = r := by
  obtain ⟨k,a,v,t,i⟩ := r
  have bounded (x : Word w) : Fin.ofNat (2^w) x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simp only [pack,WordRecord.record,bounded]

/-- Typed sorter slots reconstructed from the physical fields. On every admitted memory
callback these are exactly the emitted words. -/
def physicalSlots (t : ℕ) (e : Event w) : List (WordRecord (w+1)) :=
  (physicalFields t e).map pack

/-- All physical slots appended by a local block at its charged starting tick. -/
def historySlots : ℕ → List (Event w) → List (WordRecord (w+1))
  | _, [] => []
  | t, e :: es => physicalSlots t e ++ historySlots (t+(1+e.action.extra)) es

/-- A verified decode determines the complete typed buffer append, without extra framing
or bounds hypotheses. -/
theorem physicalSlots_of_decode (t : ℕ) (e : Event w) (slots : List (WordRecord (w+1)))
    (h : slots.map WordRecord.record = physicalFields t e) : physicalSlots t e = slots := by
  rw [physicalSlots,← h,List.map_map]
  simp only [Function.comp_def,pack_record]
  exact List.map_id slots

/-- The staged ordinary callback appends exactly these typed words. -/
theorem ordinary_slots {r : ℕ} (op : TeamMemoryCallback.Op r) (reg : Fin r → Word w)
    (t old : Word w) (bs : List Bool) (sg : Sign) :
    let act : TeamTranscript.Action (Word w) := .ordinary (some ((reg op.addr).val,
      match op with | .load .. => none | .store _ src => some (reg src)))
    TeamMemoryCallback.pair op reg t old = physicalSlots t.val ⟨act,[old],bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (ordinary_decode ..)).symm

/-- The mounted private-input loop appends the corresponding typed consecutive rows. -/
theorem burst_slots (a t : Word w) (vs : List (Word w)) (bs : List Bool) (sg : Sign)
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    TeamBurstProbe.records a t vs = physicalSlots t.val ⟨.burst a.val vs.length,vs,bs,sg⟩ :=
  (physicalSlots_of_decode _ _ _ (burst_decode a t vs bs sg ha ht)).symm

end TeamEventRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCounts
section
/-! # Unique finite-field multiplicity reports in a private cell

The bit bank first lists the network lanes and then one fixed-width subtotal per
field element. For any list of local sites and any fixed cable assignment, exactly
one tuple of subtotal words passes the cell checker. Its field-valued scanner
returns the product of all selected site entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Numbering of every bit of a subtotal following the last original wire bit. -/
noncomputable def claimAddress (w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  Fintype.card (Wire N) + (finProdFinEquiv (i,v)).val

/-- A public box record references one copy of the cell's local input tables. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 1 0]
  reportedCounts := List.ofFn fun v : Fin (Fintype.card F) => List.ofFn (claimAddress N w v)

/-- Convert a guessed tuple of subtotal words to their actual bank positions. -/
noncomputable def tail (w : ℕ) (claims : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j - Fintype.card (Wire N) < w * Fintype.card F then
    let pair := finProdFinEquiv.symm (⟨j-Fintype.card (Wire N),hj⟩ : Fin (w*Fintype.card F))
    claims pair.2 pair.1
  else false

private theorem bank_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (tail N w c) (claimAddress N w v i) = c v i := by
  have h := (finProdFinEquiv (i,v)).isLt
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,tail,Nat.add_sub_cancel_left,
    h,dite_true,Fin.eta,Equiv.symm_apply_apply]

/-- The checked subtotal at a named scalar equals the integer encoded by those
physical claim bits, including at the empty word width. -/
theorem word_claim (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow : 2^w ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hleft := word_bound (bank N a x (tail N w c)) (List.ofFn (claimAddress N w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- The scalar position selected at each stored site. -/
noncomputable def ids (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits) : List ℕ :=
  sites.map fun s => (Fintype.equivFin F (N.read table a x s)).val

private theorem siteObservations (sites : List N.Site) (table : N.Tables F) (a : N.Assignment) (x : Ports bits)
    (extra : ℕ → Bool) (w : ℕ) : (directory N sites table w).observations (bank N a x extra) =
    some ((ids N sites table a x).map fun v => (false,some v)) := by
  have visits : (directory N sites table w).occurrences = sites.map (fun s => (⟨factor N table s,0,0⟩ : Occurrence)) := by
    simp [Directory.occurrences,directory,List.map_map,Function.comp_def,List.range_succ]
  rw [Directory.observations,visits]
  clear visits
  induction sites with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,List.mapM_cons,observe_factor,Option.bind_some,ih,Option.pure_def,Option.bind_eq_bind,ids] at *

private theorem idFacts (vs : List ℕ) :
    ((vs.map fun v => (false,some v)).filterMap Prod.snd) = vs ∧
    (((vs.map fun v => (false,some v)).map Prod.fst).foldl Bool.xor false) = false := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    constructor
    · change v :: _ = v :: vs
      rw [ih.1]
    · exact ih.2

/-- The literal sparse count checks enforce exactly the true multiplicity in
every numbered field position. -/
theorem countsValid_iff (sites : List N.Site) (table : N.Tables F) (w : ℕ) (a : N.Assignment) (x : Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
      ((ids N sites table a x).map fun v => (false,some v)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_, h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- If all observations fit, there is exactly one accepted report tuple. -/
theorem unique_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (tail N w c)) (directory N sites table w).reportedCounts
        ((ids N sites table a x).map fun v => (false,some v)) := by
  let idList := ids N sites table a x
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨idList.count j.val,
    (List.count_le_length ..).trans_lt (by simpa [idList,ids] using fits)⟩
  refine ⟨fun j => wordBits w (num j), (countsValid_iff ..).mpr (fun j => by simp [num,idList]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num,idList] using ((countsValid_iff ..).mp hc j).symm

/-- Interpret each literal position as its original scalar. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (w : ℕ) :
    Fin (directory N sites table w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- With an arbitrary proposed tuple the field-valued private scanner returns
the original local product on the unique passing tuple and zero on the others. -/
theorem scan_claims (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let B := directory N sites table w
    let z := bank N a x (tail N w c)
    let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
    (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        (sites.map (N.read table a x)).prod else 0 := by
  intro B z counts
  rw [FieldPowers.cell_weight,siteObservations]
  have hp : ∀ r ∈ B.records, r.Valid B.boxes z := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes z) ∧ countsValid z B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · have hv := (countsValid_iff N sites table w a x c).mpr hc
    rw [ite_eq_left ⟨hp,hv⟩, ite_eq_left hc, (idFacts _).1,(idFacts _).2]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    unfold ids
    rw [List.map_map]
    congr 2
    funext s
    have hh := (Fintype.equivFin F (N.read table a x s)).isLt
    simp only [Function.comp_apply,FieldPowers.entry,scalar,B,directory,List.length_ofFn,hh,dite_true]
    apply (Fintype.equivFin F).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext rfl
  · have hv := (countsValid_iff N sites table w a x c).not.mpr hc
    rw [ite_eq_right (fun h => hv h.2), ite_eq_right hc]


end FieldDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellEvaluation
section
/-! # Exact physical field factors on cells of the substituted input network

A fixed tuple of original cable and port bits determines one passing report per
cell, even when a selected entry vanishes. Summing over these reported words
recovers the complete local tensor product. Partitioning sites by their actual
cell labels gives the original network contraction after summing the shared wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F]

/-- Signed sparse validation followed by deterministic finite-field output. -/
noncomputable def scan (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : N.Assignment) (x : Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table w
  let z := bank N a x (tail N w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map z
  (B.weight z : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table w))
      FieldPowers.factor (fun _ => 1) (1 + ∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- Sum over every possible report without changing the field weight or the
number of choices of the underlying cable assignment. -/
theorem sum_scan (sites : List N.Site) (table : N.Tables F) (w : ℕ) (fits : sites.length < 2^w)
    (a : N.Assignment) (x : Ports bits) :
    (∑ c, scan N sites table w a x c) = (sites.map (N.read table a x)).prod := by
  obtain ⟨chosen,ok,uniq⟩ := unique_claims N sites table w fits a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j,
    (ids N sites table a x).count j.val = ((VPVNP.RAMSerialization.wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = chosen := ⟨fun h => uniq c ((countsValid_iff ..).mpr h),
    fun h => h ▸ (countsValid_iff ..).mp ok⟩
  have val c : scan N sites table w a x c = if c = chosen then (sites.map (N.read table a x)).prod else 0 := by
    have h := scan_claims N sites table w a x c
    change scan N sites table w a x c = if good c then _ else 0 at h
    simpa only [eqc] using h
  simp [val]

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

/-- Choose an order on the sites actually assigned to this cell, as permitted
in the nonuniform literal description of the proposed network. -/
noncomputable def siteList (v : Cell) : List N.Site :=
  List.ofFn fun i : Fin (Fintype.card {s : N.Site // cell s = v}) =>
    ((Fintype.equivFin {s : N.Site // cell s = v}).symm i).val

omit [Fintype P] [Fintype F] [Fintype Cell] in
private theorem siteList_prod (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    ((siteList N cell v).map (N.read table a x)).prod = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  rw [siteList,List.map_ofFn,List.prod_ofFn]
  exact (Fintype.equivFin {s : N.Site // cell s = v}).symm.prod_comp (fun s => N.read table a x s.val)

omit [Fintype Cell] in
/-- Each cell has exactly one successful tuple at the logarithmic field width
chosen from the number of its actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : N.Assignment) (x : Ports bits) (v : Cell) :
    let w := Nat.clog 2 ((siteList N cell v).length+1)
    (∑ c, scan N (siteList N cell v) table w a x c) = ∏ s : {s : N.Site // cell s = v}, N.read table a x s.val := by
  intro w
  exact (sum_scan N _ _ w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) _ _).trans
    (siteList_prod N cell table a x v)

/-- The exact input bit-network tensor, as the product of physically checked
cell scalars summed over the independent original internal cable words. -/
theorem value_by_cells (table : N.Tables F) (x : Ports bits) :
    N.value table x = ∑ a : N.Assignment, ∏ v : Cell,
      let sites := siteList N cell v
      ∑ c, scan N sites table (Nat.clog 2 (sites.length+1)) a x c := by
  unfold Network.value
  apply Finset.sum_congr rfl
  intro a _
  rw [← Fintype.prod_fiberwise cell (N.read table a x)]
  exact Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopies
section
/-! # Sharing one finite-field cell directory across a bottom bundle

The public box record visits every copy at a stride equal to the number of
original lanes. Only one private list of literal site tables is stored.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The first bank region contains the independent original lanes for every copy. -/
noncomputable def width (copies : ℕ) : ℕ := copies * Fintype.card (Wire N)

/-- Subtotal bits follow the last copy, in bit and then scalar order. -/
noncomputable def claimAddress (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) : ℕ :=
  width N copies + (finProdFinEquiv (i,v)).val

/-- One box directory and one public repeat instruction, independent of the
number of site visits. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory where
  boxes := [sites.map (factor N table)]
  records := [.box 0 0 copies (Fintype.card (Wire N))]
  reportedCounts := List.ofFn fun j : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w j)

/-- The physical bank containing every copy and an arbitrary suffix. -/
noncomputable def bank {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < width N copies then
    let ix := finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))
    FieldDirectory.bank N (a ix.1) (x ix.1) (fun _ => false) ix.2.val
  else extra (j - width N copies)

omit [Fintype F] in
private theorem bank_read {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lane : Fin (Fintype.card (Wire N))) :
    bank N a x extra (c.val * Fintype.card (Wire N) + lane.val) =
      FieldDirectory.bank N (a c) (x c) (fun _ => false) lane.val := by
  have he : c.val * Fintype.card (Wire N) + lane.val = (finProdFinEquiv (c,lane)).val := by simp [Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp only [bank,width,(finProdFinEquiv (c,lane)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

omit [Fintype F] in
private theorem read_word {copies : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (extra : ℕ → Bool) (c : Fin copies) (lanes : List ℕ) (fit : ∀ j ∈ lanes, j < Fintype.card (Wire N)) :
    word (bank N a x extra) (lanes.map (c.val * Fintype.card (Wire N) + ·)) =
    word (FieldDirectory.bank N (a c) (x c) (fun _ => false)) lanes := by
  induction lanes with
  | nil => rfl
  | cons j js ih =>
    have h := bank_read N a x extra c ⟨j,fit j (by simp)⟩
    simp only [List.map_cons,word,h,ih (fun k hk => fit k (by simp [hk]))]

/-- A visit at its physical offset observes the original entry of that copy. -/
theorem observe_site {copies : ℕ} (table : N.Tables F) (s : N.Site) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (extra : ℕ → Bool) (c : Fin copies) :
    (factor N table s).observe (bank N a x extra) (c.val*Fintype.card (Wire N)) c.val =
      some (false,some (Fintype.equivFin F (N.read table (a c) (x c) s)).val) := by
  have fit : ∀ j ∈ addresses N s, j < Fintype.card (Wire N) := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact Fin.isLt _
  have eq := FieldDirectory.observe_factor N table s (a c) (x c) (fun _ => false) c.val
  simp only [factor,Factor.observe,Nat.zero_add] at eq ⊢
  rw [read_word N a x extra c _ fit]
  simpa only [show (fun z : ℕ => z) = id from rfl,List.map_id] using eq

/-- Ordered visits made by the repeat instruction. This is its expanded execution,
with one stored row directory for all its visits. -/
def visits {S : Type} (copies : ℕ) (sites : List S) : List (Fin copies × S) :=
  (List.finRange copies).flatMap fun c => sites.map (Prod.mk c)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- Occurrences of the real sparse directory have the exact copy number and stride. -/
theorem occurrences (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).occurrences = (visits copies sites).map
      fun cs => (⟨factor N table cs.2,cs.1.val * Fintype.card (Wire N),cs.1.val⟩ : Occurrence) := by
  simp only [Directory.occurrences,directory,visits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.getD_cons_zero,Nat.zero_add,List.map_flatMap,List.map_map,Function.comp_def]
  rw [range_eq,List.flatMap_map]

/-- All actual scalars, in copy, site order. -/
def entries {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List F :=
  (visits copies sites).map fun cs => N.read table (a cs.1) (x cs.1) cs.2

/-- Literal positions of the entries visited by all copies of a box. -/
noncomputable def ids {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) : List ℕ :=
  (entries N sites table a x).map fun v => (Fintype.equivFin F v).val

/-- The sparse box observations are exactly the positions selected by all copies,
including repeats and zero scalar values. -/
theorem observations {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (extra : ℕ → Bool) :
    (directory N sites table copies w).observations (bank N a x extra) =
      some ((ids N sites table a x).map fun j => (false,some j)) := by
  rw [Directory.observations,occurrences,ids,entries,List.map_map,List.map_map]
  induction visits copies sites with
  | nil => rfl
  | cons cs rest ih =>
    simp only [List.map_cons,List.mapM_cons,observe_site,ih,Option.pure_def,Option.bind_eq_bind,Option.bind_some,Function.comp_apply]

omit [Fintype P] in
/-- The total number of reported factors is the number of copies times the number of sites. -/
theorem ids_length {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (ids N sites table a x).length = copies * sites.length := by
  simp [ids,entries,visits,List.length_flatMap,Function.comp_def]

omit [Fintype P] [Fintype F] in
/-- Multiplying the observed scalar entries recovers all independent copies' site products. -/
theorem entries_prod [CommMonoid F] {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    (entries N sites table a x).prod = ∏ c : Fin copies, (sites.map (N.read table (a c) (x c))).prod := by
  simp only [entries,visits,List.map_flatMap,List.map_map,Function.comp_def]
  rw [List.flatMap_def,List.prod_flatten,← List.ofFn_id,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  rfl

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCell
section
/-! # A private component at one public cell of the finite-field construction

Its sites and private cables are exactly the fine sites and whole cables inside
the cell. A crossing cable has one local port, at its endpoint in this cell.
All remaining local ports are the original external inputs attached here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- An endpoint of a crossing cable at this cell. A crossing has only one such endpoint here. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- An original externally supplied port attached to a fine site inside this cell. -/
abbrev External := {p : P // cell (N.attach p) = c}

/-- Locally supplied crossing cables and original ports. -/
abbrev Port := Boundary N cell c ⊕ External N cell c

/-- The supplied words retain their original widths. -/
def portWidth : Port N cell c → ℕ :=
  Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- The one endpoint of a crossing edge lying inside the cell. -/
def endpoint (e : Boundary N cell c) : {v : N.Site // cell v = c} :=
  if hs : cell (N.src e.val.val) = c then ⟨N.src e.val.val,hs⟩
  else ⟨N.dst e.val.val,e.property.resolve_left hs⟩

/-- A tensor network for just one local box, before summing its fine private
cable words. Its internal assignment type is the cell's exact InsideAssignment. -/
abbrev network : Network D (Port N cell c) (portWidth N cell c) where
  Site := {v : N.Site // cell v = c}
  Edge := N.InsideEdge cell c
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨N.src e.val,e.property.1⟩
  dst e := ⟨N.dst e.val,e.property.2⟩
  width e := N.width e.val
  attach := Sum.elim (endpoint N cell c) (fun p => ⟨N.attach p.val,p.property⟩)
  position v := N.position v.val
  in_ball v := N.in_ball v.val

/-- The external data at this box is precisely its incident crossing words
and attached original port words. -/
def ports (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) : Ports (portWidth N cell c) :=
  fun q => match q with
    | .inl e => a e
    | .inr p => x p

omit [Fintype P] [Fintype Cell] in
/-- The local endpoint of the crossing cable agrees with the fine site that reads it. -/
private theorem endpoint_eq (v : {v : N.Site // cell v = c}) (e : N.Edge)
    (cross : cell (N.src e) ≠ cell (N.dst e)) (hv : N.src e = v.val ∨ N.dst e = v.val) :
    endpoint N cell c ⟨⟨e,cross⟩,hv.imp (fun h => (congrArg cell h).trans v.property)
      (fun h => (congrArg cell h).trans v.property)⟩ = v := by
  apply Subtype.ext
  rcases hv with hs | hd
  · simp only [endpoint,dite_eq_left ((congrArg cell hs).trans v.property)]
    exact hs
  · have hn : cell (N.src e) ≠ c := fun hs => cross (hs.trans ((congrArg cell hd).trans v.property).symm)
    simp only [endpoint,dite_eq_right hn]
    exact hd

/-- Restrict each fine table to the local network. An edge that stays in
the cell reads a private cable. Every other incident fine edge reads the
external word at its unique crossing port. -/
noncomputable def tables {A : Type*} (table : N.Tables A) : (network N cell c).Tables A :=
  fun v a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      let ends := e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)
      let hs := ends.elim id (h.trans ·)
      a ⟨⟨e.val,hs,h.symm.trans hs⟩, e.property.imp (fun hh => Subtype.ext hh) (fun hh => Subtype.ext hh)⟩
    else
      x ⟨.inl ⟨⟨e.val,h⟩,e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)⟩, endpoint_eq N cell c v _ h e.property⟩)
    (fun p => x ⟨.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩,Subtype.ext p.property⟩)

omit [Fintype P] in
/-- The complete local contraction, with exactly its local assignments and
boundary lanes, equals the corresponding polynomial or field entry in the
aggregated physical cell table. -/
theorem value_eq_cellTables {A : Type*} [CommSemiring A]
    (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables A) (a x) :
    (network N cell c).value (tables N cell c table) (ports N cell c a x) =
      N.cellTables cell position table c a x := by
  unfold Network.value Network.cellTables
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro v _
  apply congrArg (fun e => table v.val e (fun p => x ⟨p.val,(congrArg cell p.property).trans v.property⟩))
  funext e
  by_cases h : cell (N.src e.val) = cell (N.dst e.val) <;> simp [h,ports]

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCellFactors
section
/-! # The actual finite-field sparse entries of a local cell component -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

omit [Fintype P] [Fintype Cell] [DecidableEq Cell] in
private theorem wire_injective (v : N.Site) : Function.Injective (FieldDirectory.wire N v) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨⟨e,he⟩,i⟩) (⟨⟨e',he'⟩,j⟩ | ⟨⟨e',he'⟩,j⟩) h
  all_goals simp only [FieldDirectory.wire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals rfl

/-- The unique original wire or external port corresponding to a local bank bit. -/
def originalWire : Wire (network N cell c) → Wire N
  | .inl ⟨e,i⟩ => .inl ⟨e.val,i⟩
  | .inr ⟨.inl e,i⟩ => .inl ⟨e.val.val,i⟩
  | .inr ⟨.inr p,i⟩ => .inr ⟨p.val,i⟩

omit [Fintype P] [Fintype Cell] in
/-- A local private bit, crossing bit and external bit can never alias at this component. -/
theorem originalWire_injective : Function.Injective (originalWire N cell c) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨(⟨⟨e,he⟩,hc⟩ | ⟨e,he⟩),i⟩)
    (⟨⟨e',he'⟩,j⟩ | ⟨(⟨⟨e',he'⟩,hc'⟩ | ⟨e',he'⟩),j⟩) h
  all_goals simp only [originalWire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals first | rfl | exact False.elim (he' (he.1.trans he.2.symm))
                  | exact False.elim (he (he'.1.trans he'.2.symm))

omit [Fintype P] [Fintype Cell] in
private theorem crossing_end (e : Boundary N cell c) :
    N.src e.val.val = (endpoint N cell c e).val ∨ N.dst e.val.val = (endpoint N cell c e).val := by
  unfold endpoint
  split <;> simp

/-- Each incident lane at a fine site in the cell comes from the exact
corresponding internal or external lane at that original site. -/
def originalLane (v : (network N cell c).Site) : Lane (network N cell c) v → Lane N v.val
  | .inl ⟨e,i⟩ => .inl ⟨⟨e.val.val, e.property.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,i⟩
  | .inr ⟨⟨.inl e,h⟩,i⟩ => .inl ⟨⟨e.val.val, (crossing_end N cell c e).imp
      (fun he => he.trans (congrArg Subtype.val h)) (fun he => he.trans (congrArg Subtype.val h))⟩,i⟩
  | .inr ⟨⟨.inr p,h⟩,i⟩ => .inr ⟨⟨p.val,congrArg Subtype.val h⟩,i⟩

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_wire (v : (network N cell c).Site) (l : Lane (network N cell c) v) :
    wire N v.val (originalLane N cell c v l) = originalWire N cell c (wire (network N cell c) v l) := by
  rcases l with ⟨e,i⟩ | ⟨⟨e | p,h⟩,i⟩ <;> rfl

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_inj (v : (network N cell c).Site) :
    Function.Injective (originalLane N cell c v) := by
  intro a b h
  apply wire_injective
  apply originalWire_injective N cell c
  simp only [← originalLane_wire, h]

omit [Fintype Cell] in
/-- Restricting to the local bank keeps every physical site at its original
degree bound, including loops and a boundary word that crosses a cell edge. -/
theorem lane_card_le (v : (network N cell c).Site) :
    Fintype.card (Lane (network N cell c) v) ≤ Fintype.card (Lane N v.val) := by
  exact Fintype.card_le_of_injective _ (originalLane_inj N cell c v)

variable {F : Type*} [Fintype F]

omit [Fintype Cell] in
/-- A literal trivalent site needs at most three locally numbered lane addresses
and eight scalar positions, even though many such sites share a public box. -/
theorem site_factor_size (table : N.Tables F) (v : (network N cell c).Site)
    (bound : Fintype.card (Lane N v.val) ≤ 3) :
    (addresses (network N cell c) v).length ≤ 3 ∧
    (rowIds (network N cell c) (tables N cell c table) v).length ≤ 8 := by
  apply literal_size (network N cell c) (tables N cell c table) v
  apply le_trans _ bound
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (originalLane N cell c v) (originalLane_inj N cell c v)

omit [Fintype Cell] in
/-- The sparse factor at one genuine site returns its fine-table field value
on the actual local hidden assignment and supplied public boundary. -/
theorem observe_site (table : N.Tables F) (v : (network N cell c).Site)
    (z : N.InsideAssignment cell c) (a x) (tail : ℕ → Bool) (copy : ℕ) :
    (factor (network N cell c) (tables N cell c table) v).observe
      (bank (network N cell c) z (ports N cell c a x) tail) 0 copy =
      some (false,some (Fintype.equivFin F (Diagonal.CellEntries.fineFactor cell table c z v a x)).val) := by
  rw [observe_factor]
  congr 4

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamReplayValue
section
/-! # Exact field sums over physical team replay leaves

Each team assignment supplies a different input word to every copy of the fixed
validator. Its value is the sum over actual binary executions of those copies.
The common exterior assignment is chosen once for the entire contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Accepting executions at one literal site. Their keys are the exact consumed
choices and their values come from the actual terminal labels. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (w : Q → F) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) : Finset (List Bool × F) :=
  FieldReplay.leaves C w (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Expanding each processor by its exact accepting executions introduces one
independent choice tape per processor and one interior assignment per team. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin ext team, fieldValue G F pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
            ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C w start] with n hsite
  intro R r t d link inner Edge _ G hG pin ext team
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C w start u pin ext int team j)) =>
    z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [hsite _ _ _ _ _ _ _ G hG, FieldReplay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) Prod.snd).symm

/-- The whole wired network sums once over common exterior bits and, at each team,
sums all interior settings and their genuine accepting replay tuples. -/
theorem eventually_replay_contraction (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (w : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C w start) →
      ∀ pin, fieldContraction G F pin =
        ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
          ∑ int : Edge → Bool,
            ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C w start u pin ext int team j),
              ∏ j, (leaves j).val.2 := by
  filter_upwards [eventually_replay_value input u hu clock C w start] with n teamValue
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    teamValue _ _ _ _ _ _ _ G hG pin ext team

end FieldTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyRows
section
/-! # Chronology of the interleaved physical team rows

Each real sorter block starts with the local literal and exterior input, followed by
that processor's successive ordinary and burst probes. The complete rows are a
permutation of the logical chronology, with every physical phase and payload fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord)
variable {w r : ℕ}

/-- Charged time offset of a real site's first instruction, before adding the initial tick. -/
def blockOffset (blocks : Fin r → List (Event w)) (j : Fin r) : ℕ :=
  RAMBuckets.cost (fun e => e.action.extra) ((List.ofFn blocks).take j.val).flatten

/-- Typed slots appended by the real instruction interpreter. -/
abbrev historySlots {w : ℕ} := @TeamEventRecords.historySlots w

/-- Local chronological four-word fields in the real buffer's interleaved order. -/
def rowFields (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    (historyFields (1+blockOffset blocks j) (blocks j)).map widenRecord

/-- Typed slots entering the real processor's final memory pass. -/
def realRows (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) (j : Fin r) :
    List (WordRecord (w+1)) :=
  TeamTapeInputEmit.records (w+1) (TeamTapeInputEmit.rowStart input j) (input j) ++
    historySlots (1+blockOffset blocks j) (blocks j)

/-- Logical chronology, with all initializations preceding the whole block trace. -/
def chronology (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Record (Word (w+1))) :=
  TeamTapeInputEmit.probes (w+1) 0 (List.ofFn input).flatten ++
    (historyFields 1 (List.ofFn blocks).flatten).map widenRecord

private theorem probes_append (k a : ℕ) (xs ys : List Bool) :
    TeamTapeInputEmit.probes k a (xs++ys) = TeamTapeInputEmit.probes k a xs ++
      TeamTapeInputEmit.probes k (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons x xs ih =>
    simp only [List.cons_append,TeamTapeInputEmit.probes,ih,List.length_cons]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

private theorem flatten_input (k a : ℕ) (input : Fin r → List Bool) :
    (List.ofFn fun j => TeamTapeInputEmit.probes k (a+TeamTapeInputEmit.rowStart input j) (input j)).flatten =
      TeamTapeInputEmit.probes k a (List.ofFn input).flatten := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, probes_append]
    simp only [TeamTapeInputEmit.rowStart, Fin.val_zero, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
    congr 1
    rw [← ih (a+(input 0).length) (fun i => input i.succ)]
    simp [TeamTapeInputEmit.rowStart,List.ofFn_succ,Nat.add_assoc]

private theorem flatten_blocks (t : ℕ) (blocks : Fin r → List (Event w)) :
    (List.ofFn fun j => historyFields (t+blockOffset blocks j) (blocks j)).flatten =
      historyFields t (List.ofFn blocks).flatten := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons, history_append]
    simp only [blockOffset,Fin.val_zero,List.take_zero,List.flatten_nil,RAMBuckets.cost,Nat.add_zero]
    congr 1
    rw [← ih (t+RAMBuckets.cost (fun e => e.action.extra) (blocks 0)) (fun i => blocks i.succ)]
    simp [blockOffset,List.ofFn_succ,Nat.add_assoc]

private theorem interleave {α : Type*} (xs ys : Fin r → List α) :
    ((List.ofFn xs).flatten++(List.ofFn ys).flatten).Perm
      (List.ofFn fun j => xs j++ys j).flatten := by
  have h := List.flatMap_append_perm (List.ofFn (id : Fin r → Fin r)) xs ys
  simpa only [List.flatMap_def,List.map_ofFn,Function.comp_id,Function.comp_def,id_eq] using h

/-- Reading all real rows changes only the placement of the time-zero records. -/
theorem chronology_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    (chronology input blocks).Perm (List.ofFn (rowFields input blocks)).flatten := by
  have init := flatten_input (w+1) 0 input
  simp only [Nat.zero_add] at init
  have events := congrArg (List.map (TeamProbeEmit.widenRecord (w := w))) (flatten_blocks 1 blocks)
  simp only [List.map_flatten,List.map_ofFn,Function.comp_def] at events
  unfold chronology
  rw [← init,←events]
  exact interleave _ _

private theorem physicalSlots_decode (t : ℕ) (e : Event w)
    (hf : ∀ z ∈ (eventFields t e).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (physicalSlots t e).map WordRecord.record = physicalFields t e := by
  have he := TeamTapeSorting.packRow_decode ((eventFields t e).map widenRecord) hf
  rw [physicalSlots_of_decode t e _ he]
  exact he

/-- The actual bit-level block emission decodes to all and only its widened logical fields. -/
theorem historySlots_decode (t : ℕ) (es : List (Event w))
    (hf : ∀ z ∈ (historyFields t es).map widenRecord, TeamTapeSorting.ProbeFits z) :
    (historySlots t es).map WordRecord.record =
      ((historyFields t es).map widenRecord).flatMap TeamRecords.pair := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,List.map_append,List.flatMap_append]
    have hs := physicalSlots_decode t e (fun z hz => hf z (by simpa [historyFields] using Or.inl hz))
    have ht := ih (t+(1+e.action.extra)) (fun z hz => hf z (by simpa [historyFields] using Or.inr hz))
    rw [hs,ht,physicalFields]

/-- Under the word bounds each real processor's typed buffer is exactly the canonical
pair encoding of its interleaved row. -/
theorem realRows_eq_packRow (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (size : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z) :
    realRows input blocks j = TeamTapeSorting.packRow (rowFields input blocks j) hf := by
  apply (List.map_injective_iff.mpr WordRecord.record_injective)
  rw [TeamTapeSorting.packRow_decode,realRows,List.map_append,TeamTapeInputEmit.records_decode _ size,
    historySlots_decode _ _ (fun z hz => hf z (List.mem_append_right _ hz))]
  simp only [rowFields,List.flatMap_append]

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyBounds
section
/-! # Word bounds and slot capacity of the interleaved processor rows

The interval check permits a burst ending exactly at the word modulus. Each accessed
address still lies strictly below that endpoint. A chronological instruction consumes
one tick plus its burst length. Every input bit and every actual probe emits two slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamRAM TeamEventRecords
open BurstRAM (Word)
variable {w r : ℕ} {S : Type*}

private theorem burstBounds (a t q : ℕ) (vs : List (Word w))
    (ha : a+q ≤ 2^w) (ht : t+q ≤ 2^w) :
    ∀ z ∈ (TeamRecords.readBurst a t q).zipWith TeamRecords.Access.record vs,
      z.address < 2^w ∧ z.tick < 2^w := by
  induction q generalizing a t vs with
  | zero => simp [TeamRecords.readBurst]
  | succ q ih =>
    cases vs with
    | nil => simp
    | cons v vs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact ⟨by change a < _; omega, by change t < _; omega⟩
      · exact ih (a+1) (t+1) vs (by omega) (by omega) _ h

private theorem fetchedBounds (i : Instr w S) (e : Event w) (t : ℕ)
    (fetch : i.action = some e.action) (time : t+(1+e.action.extra) ≤ 2^w) :
    ∀ z ∈ eventFields t e, z.address < 2^w ∧ z.tick < 2^w := by
  obtain ⟨act,vs,bs,sg⟩ := e
  cases i with
  | accept | reject => contradiction
  | localStep n v | choose n =>
    cases fetch
    simp [eventFields,TeamTranscript.Action.accesses]
  | load a n | store a v n =>
    cases fetch
    have htime : t < 2^w := by change t+(1+0) ≤ 2^w at time; omega
    cases vs <;> simp [eventFields,TeamTranscript.Action.accesses,TeamRecords.Access.record,a.isLt,htime]
  | call a q fn n =>
    change (if a.val+q ≤ 2^w then some (.burst a.val q) else none) = some act at fetch
    split at fetch <;> try contradiction
    cases fetch
    change t+(1+q) ≤ 2^w at time
    exact burstBounds a.val t q vs ‹a.val+q ≤ 2^w› (by omega)

/-- Addresses and ticks of every locally admitted execution are represented without
wraparound, including the last word of a burst reaching the top of address space. -/
theorem historyFields_bounds {P : S → Instr w S} {start : S} {t : ℕ} {es : List (Event w)}
    (localRun : Local P start es) (budget : t+RAMBuckets.cost (fun e => e.action.extra) es ≤ 2^w) :
    ∀ z ∈ historyFields t es, z.address < 2^w ∧ z.tick < 2^w := by
  induction es generalizing start t with
  | nil => simp [historyFields]
  | cons e es ih =>
    obtain ⟨fetch,next,_,rest⟩ := localRun
    change t+((1+e.action.extra)+RAMBuckets.cost _ es) ≤ 2^w at budget
    intro z hz
    rcases List.mem_append.mp hz with head | tail
    · exact fetchedBounds (P start) e t fetch (by omega) _ head
    · exact ih rest (t := t+(1+e.action.extra)) (by omega) _ tail

private theorem inputFits (a : ℕ) (bs : List Bool) (bound : a+bs.length ≤ 2^w) :
    ∀ z ∈ TeamTapeInputEmit.probes (w+1) a bs, TeamTapeSorting.ProbeFits z := by
  induction bs generalizing a with
  | nil => simp [TeamTapeInputEmit.probes]
  | cons b bs ih =>
    simp only [List.length_cons] at bound
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨TeamTapeSorting.doubledAddress_fits (by omega : a < 2^w), Nat.two_pow_pos _⟩
    · exact ih (a+1) (by omega) _ hz

/-- In any real row, the phase ordinal, address and time all fit the widened word.
The hypothesis on the RAM path applies to the joined blocks at their global tick. -/
theorem rowFields_fit {P : S → Instr w S} {start : S} (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) (localRun : Local P start (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun e => e.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w) (j : Fin r) :
    ∀ z ∈ rowFields input blocks j, TeamTapeSorting.ProbeFits z := by
  intro z hz
  have hz' := (chronology_perm input blocks).mem_iff.mpr
    (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩)
  rcases List.mem_append.mp hz' with hi | he
  · exact inputFits 0 _ (by simpa using header) _ hi
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,ht⟩ := historyFields_bounds localRun time v hv
    exact TeamProbeEmit.probeFits_widenRecord v ha ht

/-- The last bit of each physical input segment stays inside the global header. -/
theorem row_input_size (input : Fin r → List Bool) (header : (List.ofFn input).flatten.length ≤ 2^w)
    (j : Fin r) : 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1) := by
  let xs := List.ofFn input
  have cut := congrArg (fun ys : List (List Bool) => ys.flatten.length)
    (List.take_append_drop (j.val+1) xs)
  rw [List.flatten_append, List.length_append,
    List.take_succ_eq_append_getElem (by simp [xs]),
    List.flatten_append,List.length_append] at cut
  simp only [xs, List.flatten_cons, List.flatten_nil,List.append_nil,List.getElem_ofFn] at cut
  change (TeamTapeInputEmit.rowStart input j + (input j).length) +
    (xs.drop (j.val+1)).flatten.length = xs.flatten.length at cut
  change xs.flatten.length ≤ 2^w at header
  rw [pow_succ]
  omega

private theorem historyFields_length (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ (TeamTranscript.probes Event.action t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historyFields,TeamTranscript.probes,List.length_append,eventFields,List.length_zipWith]
    exact Nat.add_le_add (Nat.min_le_left ..) (ih _)

/-- One locally charged tick accounts for at most one four-field logical probe. -/
theorem historyFields_length_le (t : ℕ) (es : List (Event w)) :
    (historyFields t es).length ≤ RAMBuckets.cost (fun e => e.action.extra) es :=
  (historyFields_length t es).trans (TeamTranscript.probes_spec Event.action t es).1

private theorem pairs_length (xs : List (TeamRecords.Record (Word w))) :
    (xs.flatMap TeamRecords.pair).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    change 2+2*xs.length = 2*(xs.length+1); omega

/-- The concrete sorter occupies exactly two slots for each emitted event record. -/
theorem historySlots_length (t : ℕ) (es : List (Event w)) :
    (historySlots t es).length = 2*(historyFields t es).length := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    simp only [historySlots,TeamEventRecords.historySlots,historyFields,physicalSlots,physicalFields,List.length_append,
      List.length_map,pairs_length,ih,Nat.mul_add]

/-- Input and instruction slots together fit a physical block of eight slots per
logical block tick when the input segment has at most three bits per tick. -/
theorem realRows_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (realRows input blocks j).length ≤ 8*H := by
  simp only [realRows,List.length_append,TeamTapeInputEmit.length_records,historySlots_length]
  have := (historyFields_length_le (1+blockOffset blocks j) (blocks j)).trans cost
  omega

private theorem input_length (k a : ℕ) (bs : List Bool) :
    (TeamTapeInputEmit.probes k a bs).length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact congrArg (·+1) (ih _)

/-- The same physical capacity in the logical-row interface of the sorter. -/
theorem rowFields_length_le (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (j : Fin r) (H : ℕ) (header : (input j).length ≤ 3*H)
    (cost : RAMBuckets.cost (fun e => e.action.extra) (blocks j) ≤ H) :
    (rowFields input blocks j).length ≤ 4*H := by
  simp only [rowFields,List.length_append,input_length,List.length_map]
  exact Nat.add_le_add header ((historyFields_length_le _ _).trans cost) |>.trans (by omega)

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end
