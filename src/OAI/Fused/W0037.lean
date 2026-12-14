-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0017
import OAI.Fused.B0300x0
import OAI.Fused.W0008
import OAI.Fused.W0010
import OAI.Fused.B0251x1
import OAI.Fused.B0297x0
import OAI.Fused.W0018a
import OAI.Fused.B0378x0
import OAI.Fused.W0011
import OAI.Fused.W0028
import OAI.Fused.B0339
import OAI.Fused.W0007
import OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
import OAI.Computability.BorderVNP.PackedTerminalSchedule
import OAI.Fused.W0024
import OAI.Fused.B0326
import OAI.Computability.BorderVNP.TeamSiteTimedCoefficient
import OAI.Fused.W0020
import OAI.Computability.BorderVNP.TeamSiteTimedScalar
import OAI.Computability.BorderVNP.TeamSiteTimedRowLaw
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseProgram
section
/-! # Closed finite-field evaluator with the real sparse exterior encoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The finite count guesser writes the real uncompressed chronological
report tail. Fragment collection and bucketing preserve occupied intervals.
After the typed task and supplemental geometry are installed, the sparse
encoder appends those true report bits to the compressed prefix and writes
the physical byte address and length consumed by slot zero. -/
def prepareSparseTasks : Code := .block [prepareReports,FragmentRows.program,FragmentBucket.program,
  TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare]

/-- The public task preparation matching the physical private decoder.
The sparse driver and every public instruction are fixed independently
of the site-dependent interval list. -/
def prepareTasksFor : Cells.Codec → Code
  | .dense => prepareTasks
  | .sparse _ => prepareSparseTasks

/-- True continuation after publication of the seven-word demands. -/
noncomputable def afterPublicationFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.seq (Evaluator.scheduleGroups n (selectorWidth n K h)) Evaluator.route)
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- True continuation after the private history programs are placed. -/
noncomputable def afterPlacementFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq (prepareTasksFor codec) privateReturns))

/-- Positive branch on the physically matched exterior encoding. -/
noncomputable def positiveFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacementFor table codec))

/-- Concrete finite program, including its actual wide startup, branch
dispatch, native fragment producer, sparse packet encoder and field calls. -/
noncomputable def programFor (table : TableEntry n b h K s → F) (codec : Cells.Codec) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positiveFor table codec)

/-- The one sparse physical evaluator for all authentic interval data. -/
noncomputable def sparseProgram (table : TableEntry n b h K s → F) : Code :=
  programFor table (.sparse fun _ => ⟨0,[],[]⟩)

/-- Sparse metadata are used by the word-correctness proof only; the
assembled native code is identical for every legal private payload. -/
theorem sparseProgram_eq (table : TableEntry n b h K s → F) (fields : ℕ → SparseExterior.Field) :
    programFor table (.sparse fields) = sparseProgram table := rfl

/-- Every positive instruction of the real sparse program returns to the
common dispatcher. -/
theorem positiveFor_returns (table : TableEntry n b h K s → F) (codec : Cells.Codec) :
    (positiveFor table codec).withoutAccept = true := by
  cases codec with
  | dense => exact positive_returns table
  | sparse fields =>
    have sparse : prepareSparseTasks.withoutAccept = true := by decide
    have dense : prepareTasks.withoutAccept = true := by decide
    simpa only [positiveFor,afterPlacementFor,prepareTasksFor,positive,afterPlacement,Code.withoutAccept,sparse,dense]
      using positive_returns table

/-- Actual chronological execution on this table uses exactly the events
and choice blocks of its corresponding positive or unit branch. -/
theorem programFor_execute_iff (table : TableEntry n b h K s → F) (codec : Cells.Codec) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((programFor table codec).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (programFor table codec) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept=true) (positiveFor_returns table codec))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedControlReturns
section
/-! # Native control returns and the two physical padding pins

At the return of the owned packet scans the signed evaluator runs the same
four instructions as the finite evaluator. Across all teams, this part of a
preparation has a unique returning chronology exactly when both ends of every
unused physical slot are zero. Its output is the memory on which the private
bottom-report stage actually starts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator BorderVNP.Cube DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {start : Bank w} {mem : Memory w}

/-- The trace consumes no private choices, carries only positive signs, fits the
physical cost bound, and returns the actual host, bundle and control writes. -/
def Inputs.ReturnImage (H : Inputs) (ret : Returns SignedPrep.controls pub mac start mem) : Prop :=
  TraceOK ret.val.1 [] ret.val.1.length ∧ traceCost ret.val.1 ≤ H.cost (pub 0).val (readings mem) ∧
    readings ret.val.2.2 = H.image (pub 0).val (readings mem)

/-- Equality of the event stream, final register bank and complete RAM of two
returning executions of the four native control stages. -/
theorem control_return_unique (p q : Returns SignedPrep.controls pub mac start mem) : p=q := by
  have eqn := p.property.unique_of_deterministic (by decide) q.property
  exact Subtype.ext (Prod.ext eqn.1 (Prod.ext eqn.2.1 eqn.2.2))

variable (H : Inputs) (ready : Ready H (pub 0).val (readings mem) w)

include ready in
/-- The native four-stage return exists and is unique exactly when the padding
test on its starting word memory passes. -/
theorem unique_return_iff_valid :
    (∃! ret : Returns SignedPrep.controls pub mac start mem, H.ReturnImage ret) ↔
      (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) := by
  constructor
  · rintro ⟨ret,_,_⟩
    exact ((run H ready).sound ret.property).1
  · intro valid
    obtain ⟨es,r,m,path,clean,cost,words⟩ := Owned.traceRun_unsigned
      ((run (s := start) H ready).complete valid) (by decide)
    exact ⟨⟨(es,r,m),path⟩,⟨clean,cost,words⟩,fun other _ => control_return_unique other _⟩

include ready in
/-- Any actual return, including one extracted from a longer preparation, passes
the local guard and has the indicated trace, cost and complete post-control memory. -/
theorem control_return_facts (ret : Returns SignedPrep.controls pub mac start mem) :
    (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem) ∧ H.ReturnImage ret := by
  have valid := ((run H ready).sound ret.property).1
  obtain ⟨p,hp,_⟩ := (unique_return_iff_valid (start := start) H ready).2 valid
  exact ⟨valid,control_return_unique p ret ▸ hp⟩

section ControlFamily

variable {Team : Type*}

/-- Simultaneous returns from the real post-ownership banks, including every
team's complete event stream, final registers and word memory. -/
abbrev TeamControls (pub : Team → Arg → Word w) (mac : Team → TeamOpcode.Macros w 8)
    (reg : Team → Bank w) (mem : Team → Memory w) :=
  ∀ u, Returns SignedPrep.controls (pub u) (mac u) (reg u) (mem u)

/-- The exact relation of the native controls to a given physical condition.
Every returning family satisfies the image description, including families
extracted from longer preparations with arbitrary subsequent report choices. -/
structure ControlFamily (program : Team → Inputs) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (mem : Team → Memory w)
    (pins : Prop) : Prop where
  /-- Unique successful family including its physical trace and output conditions. -/
  unique : (∃! ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)) ↔ pins
  /-- A simultaneous return exists exactly on the admitted physical assignments. -/
  returns : Nonempty (TeamControls pub mac reg mem) ↔ pins
  /-- Every returning family computes the specified outputs at all report inputs. -/
  images : ∀ ret : TeamControls pub mac reg mem, ∀ u, (program u).ReturnImage (ret u)

/-- On the actual four-stage entry operands, any returning family is the one
physical family singled out by the success condition. -/
theorem ControlFamily.of_ready {program : Team → Inputs} {publicWord : Team → Arg → Word w}
    {macros : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {ram : Team → Memory w}
    {pins : Prop} (readyTeam : ∀ u, Ready (program u) (publicWord u 0).val (readings (ram u)) w)
    (unique : (∃! ret : TeamControls publicWord macros reg ram, ∀ u, (program u).ReturnImage (ret u)) ↔ pins) :
    ControlFamily program publicWord macros reg ram pins := by
  have images (ret : TeamControls publicWord macros reg ram) (u : Team) :=
    (control_return_facts (program u) (readyTeam u) (ret u)).2
  refine ⟨unique,⟨?_,?_⟩,images⟩
  · rintro ⟨ret⟩
    exact unique.mp ⟨ret,images ret,fun other _ => funext fun u => control_return_unique (other u) (ret u)⟩
  · intro passed
    exact ⟨(unique.mpr passed).exists.choose⟩

end ControlFamily

open VPVNP.MotifBase HostAddress Crossing Physical NativeIntervals

variable {Team : Type*} {n d blocks b h K s D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
variable {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
variable (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
variable (image : interval.Image before interval.count dir)
variable (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}

section Teams

variable (program : Team → Inputs) (publicWord : Team → Arg → Word w)
variable (macros : Team → TeamOpcode.Macros w 8) (reg : Team → Bank w) (ram : Team → Memory w)

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (ram t)) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))).singles)
  (fun t => readings (ram t)) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t))) (readings (ram t))
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- A simultaneous returning control path exists precisely when the two physical
pins vanish on every unused slot. This path is unique as a dependent family
of actual traces, final register banks and word memories. -/
theorem team_returns_iff_pins :
    (∃! ret : ∀ t, Returns SignedPrep.controls (publicWord t) (macros t) (reg t) (ram t),
      ∀ t, (program t).ReturnImage (ret t)) ↔
    ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have physical := Padding.valid_iff_pins (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (ram t)))
    rows image cap banks headers
  constructor
  · rintro ⟨ret,_,_⟩
    exact physical.mp fun t => (control_return_facts (program t) (readyTeam t) (ret t)).1
  · intro pins
    have valid := physical.mpr pins
    choose ret result using fun t => ((unique_return_iff_valid (start := reg t) (mac := macros t)
      (program t) (readyTeam t)).mpr (valid t)).exists
    exact ⟨ret,result,fun other _ => funext fun t => control_return_unique (other t) (ret t)⟩

end Teams

section Visits

variable (id : TableEntry n b h K s → ℕ) (program : Team → Inputs)
variable (publicWord : Team → Arg → Word w) (macros : Team → TeamOpcode.Macros w 8)
variable {initial : Team → Bank w} {input : Team → Memory w}
variable (v : ∀ t, SignedPrep.Visits id (publicWord t) (macros t) (initial t) (input t))

variable (readyTeam : ∀ t, Ready (program t) (publicWord t 0).val (readings (v t).owned.val.2.2) w)
variable (banks : EndBanks i group (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).packets)
  (fun t => (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)).singles)
  (fun t => readings (v t).owned.val.2.2) single ends K s)
variable (headers : ∀ t, Padding.TailHeader i group number t
  (Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2)) (readings (v t).owned.val.2.2)
  (fun k => dir (interval.widths+k)) blocks b h K s)

include rows image readyTeam banks headers in
/-- Extract both zero pins from arbitrary returning signed preparations and identify
the precise memory, empty tape and positive trace at every actual report input. -/
theorem visits_control_pins :
    (∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
      readEnd single ends false q = false ∧ readEnd single ends true q = false) ∧
    ∀ t, (program t).ReturnImage (v t).controls := by
  have fact (t : Team) := control_return_facts (program t) (readyTeam t) (v t).controls
  have physical := Padding.valid_iff_pins
    (layout := fun t => Padding.Layout.fromFrame (publicWord t 0).val (readings (v t).owned.val.2.2))
    rows image cap banks headers
  exact ⟨physical.mp (fun t => (fact t).1),fun t => (fact t).2⟩

end Visits
end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrices
section
/-! # Finite field matrices of native report returns

Flattening the actual chronological guesses bijects the report preparer's
returning histories with the tapes of the declared length. Splitting at the
owned-cell boundaries gives one bit-major field matrix per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM TeamRAM
open TaskReadback (ReportTape Matrices)
open private rebit_inputs bits_rebit from OAI.Fused.B0378x0

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}
variable (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
local notation "Hist" => Returns prepareReports pub mac s m

include start

private theorem cover (x : Hist) :
    let bs := x.val.1.flatMap Event.choices
    bs.length = capacity rows ∧ TraceOK x.val.1 bs x.val.1.length ∧
      traceCost x.val.1 ≤ setup.slots+ticks rows ∧ readings x.val.2.2 = image l (rebit rows bs) (readings m) :=
  prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart x.property

/-- Recover the chronological report guesses from a native return. Their length
is fixed by the owned-cell headers, including when the directory is empty. -/
def Start.returnTape (x : Hist) : ReportTape rows := ⟨_,(cover start mac s x).1⟩

private theorem bijective : Function.Bijective (start.returnTape mac s) := by
  constructor
  · intro x y eq
    obtain ⟨trace,bank,mem⟩ := prepare_unique x.property y.property (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext trace (Prod.ext bank mem))
  · intro tape
    have len := rebit_length rows tape.val
    have input := rebit_inputs l l.headers rows (readings m) tape.val tape.property.symm.le
      start.headers start.rooms start.apart
    obtain ⟨es,t,mt,run,tr,_,_⟩ := prepare_run pub mac s m l (rebit rows tape.val)
      start.ptr (len ▸ start.seed) start.frame start.control (len ▸ start.endHeaders) input
    refine ⟨⟨(es,t,mt),run⟩,Subtype.ext ?_⟩
    change es.flatMap Event.choices = tape.val
    rw [tr.2.1,bits_rebit,List.take_of_length_le tape.property.le]

/-- Each tape of the physical length gives exactly one complete native return. -/
noncomputable def Start.tapeEquiv : ReportTape rows ≃ Hist :=
  (Equiv.ofBijective _ (bijective start mac s)).symm

variable (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

include fields

/-- Every owned header reserves all binary places of all the field labels. -/
theorem Start.bit_length (i : Fin rows.length) : rows[i].bits.length=l.digits*Fintype.card F := by
  simpa only [fields,Nat.mul_comm] using (start.rooms i).2.2.2.2

/-- All complete native returns, indexed by a bit-major field matrix at every
owned global cell. The return contains the chronological events, final bank
and final memory. -/
noncomputable def Start.matrixEquiv : Matrices F l.digits rows ≃ Hist :=
  (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields)).trans (start.tapeEquiv mac s)

/-- The trace has exactly the matrix tape's choices, positive signs and the
native time bound. The output memory is the full chronological write image. -/
theorem Start.matrixEquiv_spec (c : Matrices F l.digits rows) :
    let x := start.matrixEquiv mac s F fields c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    TraceOK x.val.1 bs x.val.1.length ∧ traceCost x.val.1 ≤ setup.slots+ticks rows ∧
      readings x.val.2.2 = image l (rebit rows bs) (readings m) := by
  intro x bs
  have tape := (start.tapeEquiv mac s).symm_apply_apply
    (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c)
  have eq : x.val.1.flatMap Event.choices = bs := congrArg Subtype.val tape
  simpa only [eq] using (cover start mac s x).2

/-- Read the matrix of any genuine report return directly from its own events,
in the chronological owned-row order seen by the field evaluator. -/
theorem Start.matrixEquiv_recover (x : Hist) (i : Fin rows.length) :
    ((rebit rows (x.val.1.flatMap Event.choices))[i.val]'(by simp)).bits =
      FiniteScalarRounds.stream F ((start.matrixEquiv mac s F fields).symm x i) := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have eq := (start.matrixEquiv_spec mac s F fields c).1.2.1
  simp only [c,Equiv.apply_symm_apply] at eq
  rw [eq]
  exact TaskReadback.matrixEquiv_read ..

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportMatrixReadback
section
/-! # Physical readback of the finite report matrices

At each owned global cell the returned memory contains the common report
length, two cleared supplemental counters, and one bit for every field label
and binary place. Later owned rows write disjoint physical locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM
open private shape from OAI.Fused.B0378x0
open private reportBits_eq from OAI.Fused.B0307x3

private theorem image_readback_at (l : Layout) (rows : List Row) (mem : ℕ → ℕ) (i : Fin rows.length)
    (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := image l rows mem
    let r := rows[i]
    mt (l.tails+r.number) = r.bits.length ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ k : Fin r.bits.length, mt (r.start+k.val) = r.bits[k].toNat := by
  have split : rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) = rows := by
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have endAt := final_readback l (rows.take i.val) (rows.drop (i.val+1)) rows[i.val] mem sep
  rw [split] at endAt
  apply endAt
  intro z hz a h
  obtain ⟨j,rfl⟩ := List.get_of_mem hz
  have lim := j.isLt.trans_eq (show (rows.drop (i.val+1)).length = rows.length-(i.val+1) by simp)
  let k : Fin rows.length := ⟨i.val+1+j.val,by omega⟩
  have lt : i < k := by change i.val < i.val+1+j.val; omega
  simpa only [List.get_eq_getElem,List.getElem_drop,Fin.getElem_fin,k,Fin.val_mk] using later k lt a h

private theorem Row.SameShape.outside {r s : Row} (same : r.SameShape s) (l : Layout) (a : ℕ) :
    r.Outside l a ↔ s.Outside l a := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Outside,Row.start,number,base,canonical,length]

private theorem Row.SameShape.separated {r s : Row} (same : r.SameShape s) (l : Layout) :
    r.Separated l ↔ s.Separated l := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Separated,Row.start,number,base,canonical,length]

private theorem stream_at {F : Type*} [Fintype F] {d : ℕ} (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (v : FiniteScalarRounds.Index F) (k : Fin d) :
    (FiniteScalarRounds.stream F c)[(finProdFinEquiv (k,v)).val]'(by
      rw [FiniteScalarRounds.stream_length]; exact (finProdFinEquiv (k,v)).isLt) = c v k := by
  have stream : FiniteScalarRounds.stream F c = List.ofFn fun j : Fin (d*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq c
  simp only [stream,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}

/-- An arbitrary real return preserves every address outside the public row
footprints. Report guesses can alter the words inside each footprint only. -/
theorem Start.output_outside (start : Start pub m l rows) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (x : Returns prepareReports pub mac s m) (a : ℕ) (outside : ∀ i : Fin rows.length, rows[i].Outside l a) :
    readings x.val.2.2 a = readings m a := by
  let tape := start.returnTape mac s x
  have result := prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control
    start.endHeaders start.headers start.rooms start.apart x.property
  rw [result.2.2.2]
  apply image_outside
  intro r hr
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  let i := Fin.cast (rebit_length rows tape.val) j
  exact ((shape rows tape.val tape.property.symm.le i).outside l a).mp (outside i)

/-- The actual output bank of a matrix-indexed return, at the exact physical
addresses belonging to the selected owned cell. The separation hypotheses
concern only the addresses and lengths in the original public rows. -/
theorem Start.matrixEquiv_readback (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F) (c : TaskReadback.Matrices F l.digits rows)
    (i : Fin rows.length) (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := readings (start.matrixEquiv mac s F fields c).val.2.2
    let r := rows[i]
    mt (l.tails+r.number) = l.digits*Fintype.card F ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let tape := TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c
  let fresh := rebit rows tape.val
  have len : fresh.length = rows.length := rebit_length ..
  let idx := Fin.cast len.symm i
  have same (j : Fin rows.length) := shape rows tape.val tape.property.symm.le j
  have head : rows[i].SameShape fresh[idx] := same i
  have separated := (head.separated l).mp sep
  have later' (j : Fin fresh.length) (lt : idx < j) (a : ℕ) (h : ¬ fresh[idx].Outside l a) : fresh[j].Outside l a :=
    ((same (Fin.cast len j)).outside l a).mp (later (Fin.cast len j) lt a (fun old => h ((head.outside l a).mp old)))
  have read := image_readback_at l fresh (readings m) idx separated later'
  have bits : fresh[idx].bits = FiniteScalarRounds.stream F (c i) :=
    TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i
  intro mt r
  have output : mt = image l fresh (readings m) := (start.matrixEquiv_spec mac s F fields c).2.2
  rw [output]
  change image l fresh (readings m) (l.tails+rows[i].number) = _ ∧ _
  have num : r.number = fresh[idx].number := head.1
  have beg : r.start = fresh[idx].start := congrArg₂ Nat.add head.2.1 head.2.2.1
  refine ⟨(congrArg (fun n => image l fresh (readings m) (l.tails+n)) num).trans
    (read.1.trans (head.2.2.2.symm.trans (start.bit_length F fields i))),?_,?_,?_⟩
  · rw [num]; exact read.2.1
  · rw [num]; exact read.2.2.1
  · intro v k
    let j := finProdFinEquiv (k,v)
    have size : j.val < fresh[idx].bits.length := by rw [bits,FiniteScalarRounds.stream_length]; exact j.isLt
    have bit := read.2.2.2 ⟨j.val,size⟩
    rw [beg,bit]
    have value := congrArg (fun bs : List Bool => bs[j.val]?) bits
    rw [List.getElem?_eq_getElem size,List.getElem?_eq_getElem (by rw [FiniteScalarRounds.stream_length]; exact j.isLt)] at value
    exact congrArg Bool.toNat ((Option.some.inj value).trans (stream_at (c i) v k))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorControlReportMatrix
section
/-! # Scalar reports at the original controlled receive banks

Every native scalar-report return preserves the previously delivered input of
each owned cell. Its fresh matrix follows that prefix in the global cell's
allocated receive bank. Both the lower public words and the later four-word
and six-word directories survive the report stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {w scalars digits : ℕ} {ctl : CellControlRows.Layout} {source : ℕ → ℕ}
variable {pre : BeforeTasks} {banks : CellBanks.Layout} {pub : Arg → Word w} {m : Memory w}
variable {mac : TeamOpcode.Macros w 8} {s : Bank w}
local notation "rows" => controlRows ctl source scalars digits
local notation "l" => allocatedLayout pre ctl.frame ctl.control scalars digits
local notation "Hist" => Returns prepareReports pub mac s m
variable (start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits)
  (controlRows ctl source scalars digits))
variable (inBank : ∀ i : Fin (controlRows ctl source scalars digits).length,
  (controlRows ctl source scalars digits)[i].InBank banks)
variable (count : banks.cells ≤ pre.bound.cells) (before : banks.bankStart+banks.cells*banks.stride ≤ pre.start)

include inBank count before in
/-- Recover an arbitrary report return's field matrices at the true global
cell's allocated tail, zero counters, and bit-major receive addresses. -/
theorem control_matrix_readback (F : Type*) [Fintype F] (fields : scalars = Fintype.card F)
    (x : Hist) (i : Fin (rows).length) :
    let r := rows[i]
    let mt := readings x.val.2.2
    let c := (start.matrixEquiv mac s F fields).symm x
    mt (pre.tailWidths+r.number) = digits*Fintype.card F ∧ mt (pre.counters+2*r.number) = 0 ∧
      mt (pre.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have separated : rows[i].Separated (l) := row_separated_le (inBank i) count before
  have later (j : Fin (rows).length) (lt : i < j) (a : ℕ) (hit : ¬ rows[i].Outside (l) a) : rows[j].Outside (l) a :=
    row_apart_le (inBank i) (inBank j) count before (fun eq => lt.ne (controlRow_injective eq)) a hit
  have seen := start.matrixEquiv_readback mac s F fields c i separated later
  simp only [c,Equiv.apply_symm_apply] at seen
  simpa only [allocatedLayout] using seen

include start inBank before in
/-- All the old canonical bits of this same globally owned cell remain in
its supplied bank, immediately before the newly appended field report. -/
theorem control_matrix_prefix (x : Hist) (i : Fin (rows).length) (j : ℕ) (inside : j < rows[i].canonical) :
    readings x.val.2.2 (rows[i].base+j) = readings m (rows[i].base+j) := by
  apply start.output_outside
  intro k
  exact supplied_outside_of_banks (inBank i) (inBank k) before
    (fun eq => congrArg (fun j : Fin (rows).length => rows[j]) (controlRow_injective eq)) inside

include start inBank before in
/-- All words below the original receive banks survive every possible native
report history, including the public frame, geometry and owner columns there. -/
theorem control_matrix_low (x : Hist) (a : ℕ) (low : a < banks.bankStart) : readings x.val.2.2 a = readings m a := by
  apply start.output_outside
  intro i
  have base := (inBank i).2.1
  have lo : banks.bankStart ≤ rows[i].base := by rw [base]; exact Nat.le_add_right ..
  have tail : pre.tailWidths = pre.start := rfl
  have counts : pre.start ≤ pre.counters := by
    simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  simp only [Row.Outside,Row.start,allocatedLayout]
  omega

include start inBank count before in
/-- The four-word and six-word control tables and all later addresses survive
the report pass even when the public cell reservation has unused entries. -/
theorem control_matrix_directory (x : Hist) (a : ℕ) (high : pre.four ≤ a) : readings x.val.2.2 a = readings m a :=
  start.output_outside x a (fun i => beyond_four_outside_le (inBank i) count before high)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorScalarReportDirectory
section
/-! # Native finite matrices at the allocated owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalResidueRAM

/-- The true scalar report start and receiving banks at the output of the
control publisher, including any unused global cell reservations. -/
structure Directory {w : ℕ} (pub : Arg → Word w) (m : Memory w) (pre : BeforeTasks) (banks : CellBanks.Layout)
    (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : Prop where
  start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) (controlRows ctl source scalars digits)
  inBank : ∀ i : Fin (controlRows ctl source scalars digits).length, (controlRows ctl source scalars digits)[i].InBank banks
  cells : banks.cells ≤ pre.bound.cells
  before : banks.bankStart+banks.cells*banks.stride ≤ pre.start

variable {w scalars digits : ℕ} {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {banks : CellBanks.Layout}
variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {s : Bank w} {mac : TeamOpcode.Macros w 8}
variable (d : Directory pub m pre banks ctl source scalars digits) (F : Type*) [Fintype F] (fields : scalars=Fintype.card F)
local notation "rows" => controlRows ctl source scalars digits
local notation "hist" => Returns prepareReports pub mac s m

/-- All native finite report returns are the actual chronological bit-major
matrices. Each returned cell records the exact public tail length, both cleared
counters, and the bit at every allocated scalar address. -/
theorem Directory.matrix_returns :
    let E := d.start.matrixEquiv mac s F fields
    (∀ x : hist, let values := E.symm x
      TraceOK x.val.1 ((TaskReadback.matrixEquiv F digits (rows) (d.start.bit_length F fields)) values).val x.val.1.length ∧
        traceCost x.val.1 ≤ setup.slots+ticks (rows) ∧
        ∀ i : Fin (rows).length,
          ((rebit (rows) (x.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits = FiniteScalarRounds.stream F (values i)) ∧
    (∀ (x : hist) (i : Fin (rows).length), let mt := readings x.val.2.2
      let r := rows[i]
      mt (pre.tailWidths+r.number)=digits*Fintype.card F ∧ mt (pre.counters+2*r.number)=0 ∧
        mt (pre.counters+2*r.number+1)=0 ∧
          ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val)=((E.symm x) i v k).toNat) := by
  intro E
  constructor
  · intro x values
    have result := d.start.matrixEquiv_spec mac s F fields values
    have he : d.start.matrixEquiv mac s F fields values=x := Equiv.apply_symm_apply E x
    simp only [he] at result
    exact ⟨result.1,result.2.1,fun i => d.start.matrixEquiv_recover mac s F fields x i⟩
  · exact control_matrix_readback d.start d.inBank d.cells d.before F fields

include d

/-- An arbitrary report return retains the whole primary, geometry and owner
region below the receiving banks, including owners of other teams. -/
theorem Directory.low (x : hist) (a : ℕ) (ha : a < banks.bankStart) :
    readings x.val.2.2 a=readings m a := control_matrix_low d.start d.inBank d.before x a ha

/-- The six native header words and every later reserved directory word survive
the scalar report return. -/
theorem Directory.directory_word (x : hist) (a : ℕ) (ha : pre.four ≤ a) :
    readings x.val.2.2 a=readings m a := control_matrix_directory d.start d.inBank d.cells d.before x a ha

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublication
section
/-! # Publishing the real finite candidate's delivery rows after its unique prefix

The finite bootstrap installs its ordinary demand pointer and all routing extension words.
Its guarded geometry outputs the actual network arrays and secondary controls. Two native
passes then place the immutable private data and publish the occupied seven-word requests.
The next scheduler reads the original processor rows and the same broadcast declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Crossing Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport PackedHistoryCircuit GeometryAdvice
open GeometryFrameEncoding DiagonalResidueRAM

variable {R r lit link inner n W nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank W) (lib : Fin 8 → TeamSite.Macro Q Γ nt ng)
variable (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)
variable {dim s m p C d k b o : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_image (o v : ℕ) (gapIndex : 8<v) (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b Z) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F input)
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin v → Fin (2^b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(v+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls ⟨8,gapIndex⟩).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live) input origin (readings z.val.2.2) →
      readings z.val.2.2 (controlsBase origin m C D.entries liveCount+8) = (controls ⟨8,gapIndex⟩).val → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom words z receipt img reportGap
  have base : (pub 0).val = a.frame := ops.frameBase_word _ fit
  have fr : a.frame+112 ≤ a.broadcastBase := by change a.frame+112≤a.frame+112+a.copied; omega
  have index : a.broadcastBase+L.header = a.ibase := rfl
  have last : a.ibase+a.count = a.hbase := rfl
  have limit : a.hbase+a.count = a.next := rfl
  have count : (G.pinLayout u a.ibase a.hbase a.dense).count = a.count := rfl
  have prior : a.next+7*D.candidates ≤ origin := by dsimp only [origin,fresh,Allocation.dest,Allocation.temp]; omega
  have sourceData := receipt.route_sources G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel
    (base ▸ fr) (by omega) (by omega) (by dsimp only [fresh]; rw [count]; omega)
  obtain ⟨inputs,ordinary,extension⟩ := sourceData
  have routing := routing_frame_of_words ops (withDemandBase other a.next) (directoryFields old D) origin m C D.entries liveCount
    fresh reserve gates outputs b off ell z.val.2.2 (by omega) ordinary extension
  let upper := Directory.ISA.placementBound D t.privatePairs t.livePairs extent
  have small : upper < 2^W := by
    have bound : 32*(upper+1)^4<2^W := wordRoom
    nlinarith only [bound,Nat.zero_le (upper^4),Nat.zero_le (upper^3),Nat.zero_le (upper^2)]
  have size : D.entries<2^W ∧ D.sites<2^W ∧ D.block<2^W ∧ D.description<2^W ∧ D.fields-1<2^W := by
    dsimp only [upper,Directory.ISA.placementBound,Directory.Layout.candidates] at small; omega
  obtain ⟨head,ptr,dh⟩ := routing_directory old D routing size
  have low : a.next < 2^W := by dsimp only [controlsBase,bases] at controlRoom; omega
  obtain ⟨shape,demandBase⟩ := decoded_demand_header D ops other a.next origin m C z.val.2.2 dims fit low positive ordinary dh
  have made := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live origin a.next
    (controls ⟨8,gapIndex⟩).val extent pub native z.val.2.1 z.val.2.2 head shape demandBase (by rw [ptr]; exact reportGap)
    (by rw [ptr]; exact controlRoom) (by rw [base]; omega) prior bounds teams positive sites originalCap cap wordRoom
  rw [base] at made
  obtain ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain⟩ := made
  refine ⟨es,fs,midReg,finalReg,mid,p1,place,p2,joined,paid,plain,?_⟩
  let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
  have keep := directoryPublished_low rows place ((Nat.le_add_right ..).trans prior)
  have inputLength : fields.header.length = a.frame := by
    rw [Pins.ProcessorFields.header_length]
    change r*((G.program.length+lit)+(R+1-1)*link+(G.program.length+lit)) = r*(2*(G.program.length+lit)+(R+1-1)*link)
    ring
  have pinInput : ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense))
      (Directory.ISA.publish mid a.frame a.next rows) := by
    apply inputs.congr
    · intro i hi; rw [inputLength] at hi; exact keep i (by omega) (by omega)
    · intro i hi; change i<a.count at hi; exact keep _ (by change a.ibase+i<a.next; omega) (by change a.ibase+i ≠ a.frame+9; omega)
    · intro j hj; rw [base]; simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; exact keep _ (by omega) (by omega)
  refine ⟨pinInput,⟨pinInput.broadcast.1,pinInput.broadcast.2.1,pinInput.broadcast.2.2.2.2.2.2,fun j => ?_,fun j => ?_⟩⟩
  · have hj := j.isLt
    rw [base] at extension ⊢
    exact (keep _ (by omega) (by omega)).trans (extension j)
  · have hj := j.isLt
    have valid : j.val < L.header := hj.trans_eq length
    exact (keep _ (by change a.broadcastBase+j.val<a.next; omega) (by change a.broadcastBase+j.val ≠ a.frame+9; omega)).trans
      (receipt.headerAt j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- On an actual accepted finite profile, run the private placement and demand scanner
in one RAM, retaining the routed inputs and cube header at their real addresses. -/
theorem FrontReceipt.publish_demands (D : Directory.Layout) (N : Network dim P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (F : CellAddressCircuit.Fields s m p C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (other : Arg → Word W) (old : Fin 81 → Word W) (start reserve gates off ell extent pinClock : ℕ)
    (headerBits : List Bool) (length : headerBits.length=L.header) :
    let a := ProfileArena.arena G L ([] : List (Word W))
    let liveCount := D.teams*D.sites
    let outputs := m*3+(RoutingOutputs.count m C D.entries liveCount+((C+(D.entries+C))+(28+o)))
    let fresh := a.next+7*D.candidates
    let origin := Allocation.dest fresh reserve gates outputs b
    let extra := Allocation.fields (controlsExtension (directoryFields old D) origin m C D.entries liveCount)
      fresh reserve gates outputs b off ell
    let ops := ProfileArena.operands G L ([] : List (Word W)) extra Fin.elim0 start u
    let pub := ops.bank (core (withDemandBase other a.next) origin m C)
    let f := G.transferFrame u L.header a.broadcastBase
    let fields := G.processorFields u Fin.elim0 ext a.ibase a.hbase a.dense
    let native := TeamSiteEvents.macros lib fuel
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let t := bases origin m C D.entries
    let pl := privateLayout a.frame origin m C D.entries D.description (controls 8).val
    ops.Fits W → D.teams = ops.layout.teams ∧ D.processors = ops.layout.processors ∧
      D.literal = ops.layout.literal ∧ D.link = ops.layout.link →
    D.DestinationBounds → 0<D.teams → 0<D.fields → D.processors≤D.sites → D.entries≤liveCount →
    D.fields-1<2^W → controlsBase origin m C D.entries liveCount+8<2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ z : Returns profileFront pub native bank (processorMemory fields W),
      FrontReceipt G u ext a.ibase a.hbase a.dense L.header a.broadcastBase pub bank lib ret fuel z a.copied extra
        headerBits pinClock fresh origin words → ∃ (es fs : List (TeamRAM.Event W)) (midReg finalReg : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs) (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid a.frame a.next rows
      Runs pub native PrivatePlacement.program z.val.2.1 z.val.2.2 es midReg mid ∧ pl.Image (readings z.val.2.2) D.entries (readings mid) ∧
      Runs pub native Directory.ISA.program midReg mid fs finalReg result ∧
      Runs pub native (.seq PrivatePlacement.program Directory.ISA.program) z.val.2.1 z.val.2.2 (es++fs) finalReg result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧ (∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u a.ibase a.hbase a.dense)) result ∧
      LocalRow.BootPins pub f extra headerBits result := by
  intro a liveCount outputs fresh origin extra ops pub f fields native words t pl fit dims bounds teams positive sites originalCap fieldFit
    controlRoom cap wordRoom z receipt
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input origin z.val.2.2 width receipt.rows
  exact FrontReceipt.publish_image G L u ext bank lib ret fuel o 28 (by decide) D N cell aux siteID edgeID portID F
    ((withSewnFields source).eval input) rep ids wireFit original live controls other old start reserve gates off ell extent
    pinClock headerBits length fit dims bounds teams positive sites originalCap fieldFit controlRoom cap wordRoom words z receipt img (control 8)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalEnriched
section
/-!
# Compiled terminal rounding on the complete stored state

The input directory may be part of an enriched state whose history includes
data beyond its placed tensor network. The motion computed on each such
histogram supplies both the calibrated physical output and the exact
flattened route rows used by the next epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SiteSchedule

open Shortening Shortening.Adaptive Shortening.Catalog Epoch Epoch.Round Cover Crossing Terminal Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u v

variable {D m q : ℕ} [NeZero D] {K : Type v} [Field K] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {enum : Fin q ≃ Cube D} {d V E w : ℕ} {Data : Type} [Fintype Data]
    {field : FieldBit (↥(S.source.catalog S.rounds)) (Cube D) (S.level d S.rounds+1) → Data}
    {f : Frame (Terminal.Input Data V E w)
      (Selected D S.motions ↥(allowedMoves (Cube D) S.budget) q (d+2) V E w)}
    {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} {F : S.EnrichedProgram d view}

/-- The public frame on the actual enriched terminal data chooses the common
motion for each complete histogram. The same enriched physical output meets
the calibrated potential and exact tensor bounds, and realizes every public
route row after flattening the exterior ports. -/
theorem RunsEnriched.withReturnedRows (runs : S.RunsEnriched.{u,v} d)
    (cert : S.TerminalFrame enum d V E w field f)
    (placed : ∀ z, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds z))
    (measure : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) (save : F.SaveNames)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (dir : ∀ i : F.Hist flat, Directory (F.terminal flat i) V E)
    (x : F.Hist flat → Terminal.Input Data V E w → Bool)
    (reads : ∀ i, (dir i).Reads (S.source.catalog S.rounds) field (x i)) :
    ∃ (σ : F.Hist flat → Cube D → Fin S.motions) (out : EnrichedOutput F flat initial σ),
      (∀ i, S.Minimizes (F.terminal flat i) (σ i)) ∧ ∀ i,
      (∀ τ, f.eval (x i) (.inl τ) = decide (τ=σ i)) ∧
      RouteRows.Ready enum (flattenPack S.rounds (F.terminal flat i).pack) (out.out i).routes.flatten
        (boundaryRows (dir i)).flatten (dir i).dummy (f.eval (x i) ∘ Sum.inr) := by
  choose σ hm flags row using fun i => cert (dir i) (x i) (reads i)
  obtain ⟨out⟩ := runs view F placed measure save flat initial σ hm
  refine ⟨σ,out,hm,fun i => ⟨flags i,?_⟩⟩
  exact ((row i).ready (out.out i).routes (out.origins i) (out.charges i) (out.first i)).flatten

/-- The public rows of a prescribed enriched execution at the ordinary
expansion ordinal, with all exterior attachments in row-major order. -/
theorem TerminalFrame.enrichedReturnedRows (cert : S.TerminalFrame enum d V E w field f)
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : EnrichedExecution F input route)
    (j : Fin run.expansion.terms) (dir : Directory (F.terminal run.flat (run.enum j)) V E)
    (x : Terminal.Input Data V E w → Bool) (reads : dir.Reads (S.source.catalog S.rounds) field x)
    (selected : f.eval x (.inl (run.selected (run.enum j))) = true) :
    RouteRows.Ready enum (run.expansion.pack j) (run.expansion.routes j)
      (boundaryRows dir).flatten dir.dummy (f.eval x ∘ Sum.inr) := by
  obtain ⟨σ,_,flags,row⟩ := cert dir x reads
  have heq : run.selected (run.enum j) = σ := of_decide_eq_true ((flags _).symm.trans selected)
  subst σ
  exact (row.ready (run.output.out (run.enum j)).routes (run.output.origins (run.enum j))
    (run.output.charges (run.enum j)) (run.output.first (run.enum j))).flatten

end PackedHistoryCircuit.Normalized.SiteSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedGeometry
section
/-! # Physical geometry for the trusted private timer and the sewn parse table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP UniversalMachine TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite Filter
open private start_le from OAI.Fused.B0326
open private log_dominates from OAI.Computability.BorderVNP.TeamProcessorLiteralScale

/-- One team exponent suffices for every fixed processor table, including the
table with a trusted timer. All startup words, both literal copies and the actual
interior sorting edges fit, uniformly in the number of exterior teams. -/
theorem eventually_programGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg args routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (_P : TeamOpcode.Program pc reg args routines) (_lib : Fin routines → Macro Q Γ m g)
      (physical : Program), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
        (r : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) → ∀ other : ℕ,
        Scale physical pc reg args α ξ r n other (logWidth r n^(D+1)) (Wires.sortExponent (block ξ n)) := by
  obtain ⟨u,hu,sites⟩ := eventually_siteGeometry D hα hξ hsmall horder
  obtain ⟨v,hv,caps⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro pc reg args routines m g Q Γ inst P lib physical
  let C := 2*((programPrefix physical).length+args+reg+48)
  filter_upwards [sites P lib,caps C,eventually_ge_atTop 1] with n site cap hn
  intro r hr bound other
  have geo := site r hr (admissible_smaller hn (min_le_left ..) bound) other
  have room := (cap r hr (admissible_smaller hn (min_le_right ..) bound)).1
  have wide : logWidth r n ≤ logWidth r n^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (log_dominates hr hn).1 (show 1 ≤ D+1 by omega)
  apply Scale.of_reserved P lib physical geo
  exact (Nat.mul_le_mul_left 2 (start_le physical args reg r _ n hr hn wide)).trans (by rwa [← Nat.mul_assoc])

end FieldProcessor

namespace TeamSite.TimedProcessor

open VPVNP TeamContraction TeamContraction.ProcessorSlots

/-- The installed native processor and the sewn polynomial row have the same
physical wiring. Each free string includes the true globally addressed parser
header and the site data chosen after the template. -/
theorem wiringWith_eq_sewn {pc reg args routines R r w a k e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg args routines)
    (S : SiteData R r reg args w a) (pins link : ℕ)
    (fit : fitsWith physical reg args r w a R link (k+1) e) :
    wiringWith physical P S pins link (k+1) e fit =
      Diagonal.CellEntries.SewnTape.wiring physical fit
        (fun u j => entryTail (w+1) (k+1)
          (j.val*entryStride physical (w+1) (k+1) (prefixCapacity r args reg w (k+1)+1+a) R link)
          (2^e) (S.siteBits P (k+1) e u j)) pins := rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedContraction
section
/-! # The sewn physical signed contraction on trusted-clock RAM teams

The source timer is reset on every burst using the measured length of the whole
processor word. Consequently arbitrary malformed bursts are covered by the same
row dictionary as the intended generated packets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff TeamSiteEvents
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped BigOperators Classical
variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The physically accepted and unmasked checked timed rows coincide with the exact
native events, links and signs. The statement also counts valid zero-return paths. -/
theorem eventually_installed_rows (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) :=
  eventually_installed_rows_of_models P lib mark (fun X => Row.models X distinct)

/-- Fixing the external links and summing the true internal bits of a team gives
the original bounded RAM computation on its actual initialized memory image. -/
theorem eventually_installed_value (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock :=
  eventually_installed_value_of_models P lib mark distinct (fun X => Row.models X distinct)

/-- At the true universal clock the complete physical contraction is the exterior
sum of products of original RAM values. The common threshold is chosen before
all word geometries, public tables, free pin values and exterior inputs. -/
theorem eventually_installed_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩
              (n^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_value P lib mark distinct] with n value
  intro R r w a d link e S fit hr geo hw hd hL hH pin ibase hbase starbase G F own
  rw [G.contraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl fun u _ =>
    value R r w a d link e S fit hr geo hw hd hL hH u pin ext (ibase u) (hbase u) (starbase u) (own ext u)

/-- The explicit sewn-tape specialization at the paper's paired row of positive
length. The true per-processor literal determines its global source address and
the private macro clock is measured from that entire word. -/
theorem eventually_sewn_contraction (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link (t+1) e) (hr : 0 < r)
      (geo : Geometry r (t+1) pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      ∀ (pin : Fin d → Bool) (ibase hbase starbase : Fin (R+1) → ℕ),
        let G := Diagonal.CellEntries.SewnTape.wiring (R:=R) (r:=r) (regs:=reg) (w:=w) (ec:=e)
          (width:=w+1) (k:=t) (link:=link) physical fit
          (fun u j => entryTail (w+1) (t+1)
            (j.val*entryStride physical (w+1) (t+1) (prefixCapacity r k reg w (t+1)+1+a) R link)
            (2^e) (S.siteBits P (t+1) e u j)) d
        let F := fun (ext : Exterior R r link → Bool) (u : Fin (R+1)) =>
          G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
        ∀ own : ∀ ext u j, ((F ext u).row j).length ≤ 3*S.block.val,
          Diagonal.signedContraction G.slot pin = ∑ ext, ∏ u,
            let M := geo.setup hr P (S.publicWords u) (macros lib ((t+1)^25+1)) ⟨P.base.entry,S.registers u⟩
              ((t+1)^25) (F ext u).row (own ext u)
            nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_installed_contraction P lib mark distinct)] with t ht
  exact ht

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleProgramBudget
section
/-! # The executable processor table and the normalized shortening recurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite VPVNP BurstRAM
open GeometryAdviceRate (packetWords)

/-- Quantitative (6.1) iteration, at the same rounded epoch count and exterior
link budget as the physical machine. -/
def nonlocalWidthAt (τ : ℝ) (d : ℕ) (A B ε : ℝ) (n r : ℕ) : Prop :=
  ∀ I : ℕ → ℝ, I 0 ≤ A*volume τ r n*(logWidth r n:ℝ)^d →
    (∀ i < epochs τ n, I (i+1) ≤ I i/2+B*r*(n:ℝ)^(9/10:ℝ)) →
    I (epochs τ n) ≤ ε*exterior (τ/5) r n

/-- The concrete stream for the processor's true (possibly timed) table and
its private half-literal. The prefix is computed from that table's code. -/
def programStreamAt (physical : UniversalMachine.Program) (E d : ℕ) (α A : ℝ) (n r : ℕ) : Prop :=
  ∀ original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    L.literal = literal α n →
    let w := logWidth r n^(E+1)
    let start := freeStartWith physical r 32 64 w n
    let words := packetWords gates u o b
    let bits := words*w
    let stripe := geometryStripe L.literal bits r dense words
    JointRoom L start (FieldProcessor.freeWidth physical α 32 64 r w n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b w+bits ≤ r*width n (95/100:ℝ)

/-- Geometry for the actual supplied public table, including the trusted
private timer, and the nonlocal-width allowance for every measured history. -/
structure ProgramBudget (α τ : ℝ) (E d : ℕ) (ω : ℝ) : Prop where
  table : ∀ {pc μ g : ℕ} {Q Γ : Type} [Fintype Q]
    (_P : TeamOpcode.Program pc 64 32 8) (_lib : Fin 8 → Macro Q Γ μ g)
    (physical : UniversalMachine.Program), AdmissibleRange ω (fun n r => ∀ other : ℕ,
      FieldProcessor.Scale physical pc 64 32 α (τ/5) r n other (logWidth r n^(E+1))
        (Wires.sortExponent (block (τ/5) n)))
  stream : ∀ A : ℝ, 0 ≤ A → ∀ physical, AdmissibleRange ω (programStreamAt physical E d α A)
  nonlocalWidth : ∀ A B ε : ℝ, 0 ≤ A → 0 ≤ B → 0 < ε →
    AdmissibleRange ω (nonlocalWidthAt τ d A B ε)

theorem ProgramBudget.shrink {α τ : ℝ} {E d : ℕ} {u v : ℝ}
    (h : ProgramBudget α τ E d v) (le : u ≤ v) : ProgramBudget α τ E d u where
  table P lib physical := (h.table P lib physical).shrink le
  stream A ha physical := (h.stream A ha physical).shrink le
  nonlocalWidth A B ε ha hb hε := (h.nonlocalWidth A B ε ha hb hε).shrink le

theorem exists_programBudget {α τ : ℝ} (_ha : 0 < α) (hs : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ProgramBudget α τ E d ω := by
  obtain ⟨wp,hp,programs⟩ := FieldProcessor.eventually_programGeometry E
    (show α < 3 by linarith) (show 0 < τ/5 by positivity) (by linarith) (by linarith)
  obtain ⟨wd,hd,decay⟩ := Packing.eventually_charged_width ht (by linarith) d
  obtain ⟨ws,hws,stripes⟩ := GeometryAdviceRate.eventually_fits d (E+1) (α := α) (by linarith)
  refine ⟨min wp (min ws wd),lt_min hp (lt_min hws hd),⟨?_,?_,?_⟩⟩
  · intro pc μ g Q Γ inst P lib physical
    exact (show AdmissibleRange wp _ from programs P lib physical).shrink (min_le_left ..)
  · intro A hA physical
    apply AdmissibleRange.shrink (v := ws) _ ((min_le_right ..).trans (min_le_left ..))
    filter_upwards [stripes A 1 hA (by norm_num) physical 32 64] with n fit
    intro r hr range original gates u o b dense L hb hg size lit w start words bits stripe
    have hw : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by simp [w]
    obtain ⟨time,head,cap,_,endCap⟩ := fit r original gates u o b w hr range hb hg size hw
    have hstart : start ≤ L.literal/4 := lit ▸ head.le
    refine ⟨⟨?_,le_rfl,?_,?_⟩,cap,time⟩
    · change start+(literal α n-start)=L.literal
      rw [← lit]; omega
    · change start+0 ≤ L.literal/4
      omega
    · simpa only [stripe,geometryStripe,lit] using endCap
  · intro A B ε ha hb hε
    exact (show AdmissibleRange wd _ from decay A B ε ha hb hε).shrink ((min_le_right ..).trans (min_le_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI
end
