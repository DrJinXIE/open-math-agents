-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0357
import OAI.Fused.B0364
import OAI.Fused.B0365
import OAI.Fused.B0363x0
import OAI.Fused.B0293x0
import OAI.Fused.B0356
import OAI.Fused.B0312
import OAI.Fused.B0340x0
import OAI.Fused.B0307x3
import OAI.Fused.B0278x0
import OAI.Fused.B0301x2
import OAI.Fused.B0349x1
import OAI.Fused.B0361a

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenCensus
section
/-! # The physical width of the private description prefix in each receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open Directory Directory.PrivateBank
open scoped Classical

variable {D s m n C e k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {σ : Type*} [Fintype σ]
variable (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C e k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
variable {mem : ℕ → ℕ} (image : Image F (siteID ∘ original) (portID ∘ live) x origin mem)
local notation "l" => privateLayout frame origin m C J desc gap

/-- The original supplied inputs, the one reserved gap and exactly the
descriptions assigned to this cell occupy the complete compact receiving slab. -/
theorem cell_bank_size (c : Fin C) :
    let slots := fun v : SuppliedWord N cell => v.1
    let getCell := Sum.elim (Sum.elim slots id) (cell ∘ original)
    let widths := Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc)
    DataSlabs.size getCell widths c =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  intro slots getCell widths
  change (∑ i, if getCell i=c then widths i else 0)=_
  rw [Fintype.sum_sum_type]
  change DataSlabs.size (Sum.elim slots id) (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) c + _=_
  rw [reservedSize,dataSlabs_size]
  rfl

include net codes fit image

/-- The RAM census of every final cell equals the semantic supplied widths
and the original descriptions whose retained hosts lie in this cell. -/
theorem Image.private_census (c : Fin C) :
    mem ((l).supplied+c.val)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  have supplied : mem ((l).supplied+c.val)=suppliedSize N cell c := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c
  rw [supplied]
  apply congrArg (suppliedSize N cell c + gap + ·)
  have loc (i : Fin J) : (cell ∘ original) i=c ↔ (l).owner mem i.val=c.val :=
    Fin.ext_iff.trans (by simp only [owners,Function.comp_apply])
  simp only [DataSlabs.size,loc,PrivatePlacement.prefixCounts]
  exact (Fin.sum_univ_eq_sum_range (fun i => if (l).owner mem i=c.val then desc else 0) J).symm

/-- Actual cell-wise capacity proves all native prefix pointers fit. This only
charges descriptions belonging to the currently addressed cell. -/
theorem Image.privateFit_of_census {stride : ℕ} (fr : frame+92 < 2^w)
    (ctl : mem (frame+92)+8 < 2^w) (arr : (bases origin m C J).livePairs < 2^w)
    (strideFit : stride < 2^w) (room : ∀ c, suppliedSize N cell c+gap+
      DataSlabs.size (cell ∘ original) (fun _ => desc) c ≤ stride) : (l).Fits w mem := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  constructor
  case frame => exact fr
  case control => exact ctl
  case owners => intro i hi; exact (owners ⟨i,hi⟩).trans_lt (cell (original ⟨i,hi⟩)).isLt
  case values =>
    intro i hi
    let c := cell (original ⟨i,hi⟩)
    have key : (l).owner mem i=c.val := owners ⟨i,hi⟩
    have full := (image.private_census N cell aux siteID edgeID portID F net codes fit original live
      frame origin desc gap c).trans_le (room c)
    have mono : PrivatePlacement.prefixCounts ((l).owner mem) desc (i+1) c.val ≤
        PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    simp only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] at mono
    change mem ((l).supplied+(l).owner mem i)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i) < _ ∧
      PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i)+desc < _
    rw [key]
    unfold PrivatePlacement.prefixCounts at full ⊢
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at arr ⊢
  all_goals omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsBatch
section
/-! # Complete traversal and exact tape replay of native finite report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM
open TeamContraction

/-- All memory updates, in true owned-row order. -/
def image (l : Layout) (rows : List Row) (m : ℕ → ℕ) := rows.foldl (fun mem row => row.image l mem) m

/-- The public three header reads and address bounds at their actual
chronological locations. The recursively computed memory is the preceding
row's explicit counter and bit image. -/
def Inputs (l : Layout) (w : ℕ) : List Row → ℕ → (ℕ → ℕ) → Prop
  | [],_,_ => True
  | r::rs,p,m => r.Stored p m ∧ r.Fits l w p ∧ Inputs l w rs (p+6) (r.image l m)

/-- All report guesses, and all deterministic work for exactly those rows. -/
def ticks : List Row → ℕ
  | [] => 1
  | r::rs => 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (rows : List Row) (s : Bank w) (m : Memory w) (p : ℕ)
    (loaded : l.Loaded (readings s)) (ptr : (s 0).val=p) (stop : (s 1).val=p+6*rows.length)
    (inputs : Inputs l w rows p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cell) s m es t mt ∧
      TraceOK es (rows.flatMap Row.bits) (ticks rows) ∧ traceCost es=ticks rows ∧ readings mt=image l rows (readings m) := by
  induction rows generalizing s m p with
  | nil =>
    have endLoop : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; simp [ptr,stop]
    exact ⟨_,s,m,.whileDone endLoop,by simp [TraceOK,tick,ticks],
      by simp [traceCost,tick,ticks,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],rfl⟩
  | cons r rs ih =>
    have advance : p+6*(r::rs).length=p+6+6*rs.length := by simp; omega
    have runLoop : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,advance]; omega
    obtain ⟨es,u,mu,one,trace,cost,mem,pos,limit,keep⟩ :=
      cell_run pub mac s m l r p ptr loaded inputs.1 inputs.2.1
    obtain ⟨fs,t,mt,rest,tail,bound,final⟩ := ih u mu (p+6) keep pos (limit.trans (stop.trans advance)) (mem ▸ inputs.2.2)
    refine ⟨_,_,_,.whileStep runLoop one rest,?_,?_,?_⟩
    · rw [ticks,show 1+(beginCell.slots+publish.slots+6*r.bits.length+6)+ticks rs =
        (beginCell.slots+publish.slots+6*r.bits.length+6+ticks rs)+1 by omega]
      exact (trace.append tail).cons_tick
    · change 1+traceCost (es++fs)=_
      rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,cost,bound,ticks]
      omega
    · rw [final,mem]; rfl

/-- A complete native preparation for any chosen chronological field report
bits. The final image covers all report tails and all supplement counters,
and every prefix bit is consumed at its real owned-cell address. -/
theorem prepare_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (room : l.headers+6*rows.length < 2^w)
    (inputs : Inputs l w rows l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareReports s m es t mt ∧ TraceOK es (rows.flatMap Row.bits) es.length ∧
      traceCost es ≤ setup.slots+ticks rows ∧ readings mt=image l rows (readings m) := by
  obtain ⟨as,u,init,head,hcost,loaded,pos,stop⟩ := setup_run pub mac s m l rows.length ptr seed frame control room
  obtain ⟨bs,t,mt,run,body,bcost,mem⟩ := loop_run pub mac l rows u m l.headers loaded pos stop inputs
  refine ⟨_,_,_,init.seq run,?_,?_,mem⟩
  · simpa only [List.nil_append,List.length_append,← body.1] using head.append body
  · rw [show traceCost (as++bs)=traceCost as+traceCost bs from VPVNP.RAMBuckets.cost_append ..,bcost]
    omega

/-- A second native run using the same supplied choices must have the same
return, memory and chronological execution. This rules out surplus private
branch traces in the report preparer. -/
theorem prepare_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {es fs t u mt mu} (first : Runs pub mac prepareReports s m es t mt)
    (second : Runs pub mac prepareReports s m fs u mu)
    (bits : es.flatMap Event.choices=fs.flatMap Event.choices) : es=fs ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareReports) (by decide) first second (tail := []) (tail' := []) (by simpa using bits)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsMemory
section
/-! # Readback of real owned-cell scalar tails and zero supplement counters

The six-word producer fixes the physical supplied base and canonical prefix of
each globally owned cell. Distinct output words and intervals preserve every
earlier report, supplement counter, and subsequent public header read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM Packing.BottomReports

/-- An address outside all three public counters and the fresh bit region of this cell. -/
def Row.Outside (r : Row) (l : Layout) (a : ℕ) : Prop :=
  a ≠ l.tails+r.number ∧ a ≠ l.counters+2*r.number ∧ a ≠ l.counters+2*r.number+1 ∧
  (a < r.start ∨ r.start+r.bits.length ≤ a)

/-- The three bookkeeping cells are distinct from each other and from the guessed tail. -/
def Row.Separated (r : Row) (l : Layout) : Prop :=
  (l.tails+r.number ≠ l.counters+2*r.number ∧ l.tails+r.number ≠ l.counters+2*r.number+1) ∧
  ∀ a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1],
    a < r.start ∨ r.start+r.bits.length ≤ a

/-- Every address outside the actual local writes keeps its incoming word. -/
theorem Row.image_outside (r : Row) (l : Layout) (m : ℕ → ℕ) {a : ℕ} (h : r.Outside l a) :
    r.image l m a=m a := by
  obtain ⟨ht,hc,hc',hb⟩ := h
  rw [Row.image,Writer.write_outside _ _ _ _ (by simpa using hb)]
  simp [Row.counters,Function.update,ht,hc,hc']

/-- The two zero counters, exact bit length, and every physical scalar bit
can be read back from the native row output. -/
theorem Row.readback (r : Row) (l : Layout) (m : ℕ → ℕ) (sep : r.Separated l) :
    let mt := r.image l m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  intro mt
  have atCounter (a : ℕ) (h : a ∈ [l.tails+r.number,l.counters+2*r.number,l.counters+2*r.number+1]) :
      mt a=r.counters l m a := Writer.write_outside _ _ _ _ (by simpa using sep.2 a h)
  refine ⟨?_,?_,?_,?_⟩
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update,sep.1.1,sep.1.2]
  · rw [atCounter _ (by simp)]
    simp [Row.counters,Function.update]
  · rw [atCounter _ (by simp)]
    simp [Row.counters]
  · intro j
    let k : Fin (r.bits.map Bool.toNat).length := ⟨j.val,by simp⟩
    have get := Writer.write_read (r.counters l m) r.start (r.bits.map Bool.toNat) k
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=r.bits[j.val].toNat
    change Writer.write (r.counters l m) r.start (r.bits.map Bool.toNat) (r.start+j.val)=(r.bits.map Bool.toNat)[j.val] at get
    simpa only [List.getElem_map] using get

/-- Later disjoint writes preserve an earlier observed word through the full
chronological list. -/
theorem image_outside (l : Layout) (rows : List Row) (m : ℕ → ℕ) {a : ℕ} (h : ∀ r ∈ rows, r.Outside l a) :
    image l rows m a=m a := by
  induction rows generalizing m with
  | nil => rfl
  | cons r rs ih =>
    change image l rs (r.image l m) a=_
    rw [ih _ (fun s hs => h s (List.mem_cons_of_mem _ hs)),r.image_outside _ _ (h r List.mem_cons_self)]

/-- Final readback for any selected row in the real native traversal. -/
theorem final_readback (l : Layout) (early late : List Row) (r : Row) (m : ℕ → ℕ) (sep : r.Separated l)
    (apart : ∀ z ∈ late, ∀ a, ¬r.Outside l a → z.Outside l a) :
    let mt := image l (early++r::late) m
    mt (l.tails+r.number)=r.bits.length ∧ mt (l.counters+2*r.number)=0 ∧
      mt (l.counters+2*r.number+1)=0 ∧ ∀ j : Fin r.bits.length, mt (r.start+j.val)=r.bits[j].toNat := by
  let old := image l early m
  let mid := r.image l old
  intro mt
  have eq (a : ℕ) (h : ¬r.Outside l a) : mt a=mid a := by
    change List.foldl (fun mem row => row.image l mem) m (early++r::late) a=_
    rw [List.foldl_append]
    exact image_outside l late mid (fun z hz => apart z hz a h)
  have result := r.readback l old sep
  refine ⟨(eq _ (by simp [Row.Outside])).trans result.1,(eq _ (by simp [Row.Outside])).trans result.2.1,
    (eq _ (by simp [Row.Outside])).trans result.2.2.1,fun j => ?_⟩
  exact (eq _ (by have := j.isLt; unfold Row.Outside; omega)).trans (result.2.2.2 j)

/-- Native chronological input conditions follow from actual initial headers,
individual address bounds, and separation of earlier writes from later header words. -/
theorem inputs_from_stored (l : Layout) (w p : ℕ) (rows : List Row) (m : ℕ → ℕ)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w rows p m := by
  induction rows generalizing p m with
  | nil => trivial
  | cons r rs ih =>
    have h0 := headers 0
    have f0 := room 0
    refine ⟨by simpa using h0,by simpa using f0,ih (p+6) (r.image l m) ?_ ?_ ?_⟩
    · intro i
      have pos : p+6*i.succ.val=p+6+6*i.val := by simp; omega
      have h := headers i.succ
      change rs[i].Stored (p+6*i.succ.val) m at h
      rw [pos] at h
      have a (k : Fin 3) : r.image l m (p+6+6*i.val+k.val)=m (p+6+6*i.val+k.val) :=
        r.image_outside l m (by
          have hsep := apart 0 i.succ (Fin.succ_pos i) k
          change r.Outside l (p+6*i.succ.val+k.val) at hsep
          rwa [pos] at hsep)
      exact ⟨(a 0).trans h.1,(a 1).trans h.2.1,(a 2).trans h.2.2⟩
    · intro i
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room i.succ
    · intro i j h k
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) k

/-- Field preparation reads the actual six-word controller's owned global cell
number, supplied base and canonical count. -/
theorem controller_header (l : CellControlRows.Layout) (mem : ℕ → ℕ) {w j : ℕ}
    (fit : l.Room w) (owned : j < l.before mem l.cells) (bs : List Bool) :
    let c := TypedTaskBuilder.globalCell l.toLayout mem j
    let row : Row := ⟨c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),bs⟩
    row.Stored (l.six+6*j) (l.published mem) := by
  intro c r
  have get := (CellControlRows.published_rows l mem fit owned).1
  exact ⟨get ⟨0,by change 0 < 6; decide⟩,get ⟨1,by change 1 < 6; decide⟩,get ⟨2,by change 2 < 6; decide⟩⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsReady
section
/-! # Constructing the finite-cell evaluator input after the real supplemental splice

The physical seven-word task rows and four-word controls select the owned
packets. The splice rewrites their descriptor intervals. Its counter inputs
are zero on finite-only cells. The proof obtains source storage and ownership
from these physical rows and uses the same chronological supplied scalar bits
for the validator and scalar stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The concrete evaluator inputs obtained from the owned packet table and
the actual scalar report matrices. A global cell selects its packet by its
true local rank in the ownership scan. -/
noncomputable def inputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) :
    Cells.Inputs F where
  layout := l
  publicMem := raw
  rows i := ⟨(owned i).typed,globalCell l raw i,supplied i,FiniteScalarRounds.stream F (claims i)⟩
  cells i := TypedBatch.cellInput (owned (l.before raw i)).placed
  digits := digits
  claim := claims

/-- The sparse splice only touches its own merged-count and descriptor words.
These public frame, control, tail and call addresses must survive it. -/
def MetaOutside (l : TypedTaskBuilder.Layout) (count : ℕ) (owned : ℕ → Supplement.Batch.Owned Site) : Prop :=
  ∀ j < count,
    (∀ k < 112, (owned j).cell.Outside (l.frame+k)) ∧
    (∀ k < 8, (owned j).cell.Outside (l.control+k)) ∧
    (∀ k < l.cells, (owned j).cell.Outside (l.tails+k) ∧ (owned j).cell.Outside (l.call k))

/-- All conditions of the actual two-call finite cell program after the
supplemental initializer. The true task and source storage conditions follow
from its proved physical readback, and each globally owned call is matched to
its task through the ownership scan. -/
theorem prepared_after_splice {w n controls : ℕ} (pub : Arg → Word w) (m : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (fields : l.Fields (readings m))
    (width : (m (l.frame+30)).val=w) (num : (m (l.frame+90)).val=l.before raw l.cells)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (owned i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (initial : ∀ i < l.before raw l.cells, Supplement.Batch.Initial (owned i) l.tasks controls i m)
    (alloc : Supplement.Batch.Allocation l.frame l.tasks controls (l.before raw l.cells) w owned)
    (apart : MetaOutside l (l.before raw l.cells) owned)
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < l.before raw l.cells, (owned i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < l.before raw l.cells, (owned i).extra=[])
    (bank : ∀ i < l.before raw l.cells, (owned i).placed.external=supplied i++FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < l.before raw l.cells, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < l.before raw l.cells, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < l.before raw l.cells, ((owned i).typed.cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < l.before raw l.cells, (owned i).placed.directory.ProfileWidths ∧
      TypedBatch.cellClock w (TypedBatch.cellInput (owned i).placed) ≤ n^25) :
    Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Supplement.Batch.written m (fun i => (owned i).cell) (l.before raw l.cells)) n := by
  let count := l.before raw l.cells
  let cs := fun i => (owned i).cell
  let mt := Supplement.Batch.written m cs count
  have keep (a : ℕ) (h : ∀ j < count, (owned j).cell.Outside a) : (mt a).val=(m a).val :=
    congrArg Fin.val (Supplement.Batch.preserve m cs (i:=0) (Nat.zero_le _) a (fun j _ hj => h j hj))
  have outer (j : ℕ) (h : j < 112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j h)
  have inner (j : ℕ) (h : j < 8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j h)
  have frame : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory
    rw [ptr]
    congr 1
    · exact frame.outer.1
    · exact frame.outer.2.2.1
    · exact frame.outer.2.2.2.1
  have cellAddr (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]
    simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have owns (i : ℕ) (hi : i < l.cells) (hm : (mt (l.call i)).val=l.team) : l.owner raw i=l.team :=
    (owner i hi).symm.trans ((keep (l.call i) (fun j hj => ((apart j hj).2.2 i hi).2)).symm.trans hm)
  change Cells.Prepared (inputs l raw owned supplied digits claims) pub mt n
  refine ⟨ptr,frame,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,bank,?_,fun _ _ => rfl,scalar,?_,?_⟩
  · intro i hi
    exact Supplement.Batch.task_row m cs (owned i).typed (initial i hi).taskRow (fun k hk j hj => alloc.taskRows i hi k hk j hj)
  · intro i hi
    have init := initial i hi
    apply Supplement.Batch.typed_stored m cs hi (owned i).placed (owned i).geometry (owned i).callRow
      (owned i).extra rfl init.report init.prefixEnd init.stored init.mergeRoom init.original init.separateCount
    · exact alloc.originals i hi
    · exact alloc.patched i hi
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i hi)
  · refine ⟨?_,cap⟩
    intro i hi hm
    rw [cellAddr] at hm ⊢
    rw [dispatch] at hi hm
    have own := owns i hi hm
    let rank := l.before raw i
    have rk : rank < count := l.before_strict raw hi own
    refine ⟨rank,rk,(call rank rk).trans (congrArg l.call (global_at l raw hi own)),?_⟩
    change (Supplement.task (owned rank).layout (owned rank).placed (owned rank).geometry (owned rank).extra).payload =
      CellSparse.Packet.input (owned rank).placed.directory (owned rank).placed.privateWires (owned rank).placed.external
    rw [Supplement.payload_eq,zero rank rk,List.append_nil]
    rfl
  · intro i hi hm
    rw [cellAddr] at hm
    rw [dispatch] at hi hm
    exact legal (l.before raw i) (l.before_strict raw hi (owns i hi hm))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsInverse
section
/-! # Recovering every actual finite report-preparation branch

Replay an arbitrary observed tape with trailing padding. The deterministic
clocked traversal consumes exactly the declared scalar positions and ends at
the same memory and bank. The physical bit-major matrix is uniquely readable
from those bits, including the empty case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM

/-- Required number of fresh bits in all the owned rows. -/
def capacity (rows : List Row) := (rows.flatMap Row.bits).length

/-- Split a chronological choice stream at the actual row boundaries. -/
def rebit : List Row → List Bool → List Row
  | [],_ => []
  | r::rs,t => {r with bits := t.take r.bits.length} :: rebit rs (t.drop r.bits.length)

@[simp] theorem rebit_length (rows : List Row) (t : List Bool) : (rebit rows t).length=rows.length := by
  induction rows generalizing t <;> simp [rebit, *]

/-- Shapes and addresses of two row records coincide. -/
def Row.SameShape (a b : Row) :=
  a.number=b.number ∧ a.base=b.base ∧ a.canonical=b.canonical ∧ a.bits.length=b.bits.length

private theorem capacity_cons (r : Row) (rs : List Row) : capacity (r::rs)=r.bits.length+capacity rs := by
  simp [capacity]

/-- All physical report cost is constant per row plus six ticks per supplied bit. -/
theorem ticks_eq (rows : List Row) :
    ticks rows=1+rows.length*(beginCell.slots+publish.slots+7)+6*capacity rows := by
  induction rows with
  | nil => simp [ticks,capacity]
  | cons r rs ih => rw [ticks,ih,capacity_cons,List.length_cons]; ring

private theorem shape (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length)
    (i : Fin rs.length) : rs[i].SameShape ((rebit rs t)[i.val]'(by simp)) := by
  induction rs generalizing t with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    rw [capacity_cons] at room
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rebit,Row.SameShape,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    · exact ih (t.drop r.bits.length) (by simp [List.length_drop]; omega) j

private theorem bits_rebit (rs : List Row) (t : List Bool) :
    (rebit rs t).flatMap Row.bits = t.take (capacity rs) := by
  induction rs generalizing t with
  | nil => simp [rebit,capacity]
  | cons r rs ih => simp only [rebit,List.flatMap_cons,capacity_cons,ih,List.take_add]

private theorem shape_ticks {rs : List Row} {t : List Bool} (room : capacity rs ≤ t.length) :
    ticks (rebit rs t)=ticks rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    simp only [rebit,ticks,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    rw [ih (by simp [List.length_drop]; omega)]

private theorem rebit_exact (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length) :
    rebit rs ((rebit rs t).flatMap Row.bits) = rebit rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    let first := t.take r.bits.length
    let rest := t.drop r.bits.length
    let bs := (rebit rs rest).flatMap Row.bits
    have len : first.length=r.bits.length := List.length_take_of_le (by omega)
    have tk : (first++bs).take r.bits.length=first := by simpa only [len] using (List.take_left (l₁:=first) (l₂:=bs))
    have dr : (first++bs).drop r.bits.length=bs := by simpa only [len] using (List.drop_left (l₁:=first) (l₂:=bs))
    change {r with bits := (first++bs).take r.bits.length}::rebit rs ((first++bs).drop r.bits.length) = _
    rw [tk,dr,ih (t:=rest) (by simp [rest,List.length_drop]; omega)]
    rfl

private theorem rebit_inputs {w : ℕ} (l : Layout) (p : ℕ) (rows : List Row) (m : ℕ → ℕ) (t : List Bool)
    (long : capacity rows ≤ t.length) (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w (rebit rows t) p m := by
  apply inputs_from_stored
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,_⟩ := shape rows t long j
    have hr := headers j
    exact ⟨hr.1.trans hn,hr.2.1.trans hb,hr.2.2.trans hc⟩
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long j
    have hr := room j
    change (rebit rows t)[j.val].Fits l w (p+6*j.val)
    simpa only [Row.Fits,Row.start,← hn,← hb,← hc,← hl] using hr
  · intro i j lt k
    let a := Fin.cast (rebit_length rows t) i
    let b := Fin.cast (rebit_length rows t) j
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long a
    have old := apart a b lt k
    change (rebit rows t)[a.val].Outside l (p+6*b.val+k.val)
    simpa only [Row.Outside,Row.start,← hn,← hb,← hc,← hl] using old

/-- Exhaustive inverse for any real report-preparation run. Both the physical
memory image and native trace cost are forced by its exact observed choice
string. Only initial headers, numerical bounds and actual write separation
are needed. -/
theorem prepare_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (space : l.headers+6*rows.length < 2^w)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m))
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val))
    {es u mu} (run : Runs pub mac prepareReports s m es u mu) :
    let choices := es.flatMap Event.choices
    choices.length=capacity rows ∧ TraceOK es choices es.length ∧ traceCost es ≤ setup.slots+ticks rows ∧
      readings mu=image l (rebit rows choices) (readings m) := by
  intro choices
  let t := choices++List.replicate (capacity rows) false
  have long : capacity rows ≤ t.length := by simp [t]
  let fresh := rebit rows t
  have length : fresh.length=rows.length := rebit_length ..
  have input := rebit_inputs l l.headers rows (readings m) t long headers room apart
  obtain ⟨fs,v,mv,rr,tr,cost,mem⟩ := prepare_run pub mac s m l fresh ptr (length ▸ seed) frame control (length ▸ space) input
  have tape : choices++List.replicate (capacity rows) false=(fs.flatMap Event.choices)++t.drop (capacity rows) := by
    rw [tr.2.1,bits_rebit]
    exact (List.take_append_drop _ t).symm
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c:=prepareReports) (by decide) run rr tape
  have chosen : choices=fresh.flatMap Row.bits := tr.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [chosen,bits_rebit,List.length_take_of_le long]
  · exact ⟨rfl,rfl,tr.2.2⟩
  · exact cost.trans_eq (congrArg (setup.slots+·) (shape_ticks long))
  · rw [chosen,rebit_exact rows t long]
    exact mem

open private reportBits_eq from OAI.Fused.B0307x3

/-- Every physical bit stream of the prescribed length is the bit-major encoding
of exactly one field report matrix, even at zero width. -/
theorem decode_unique (F : Type*) [Fintype F] (digits : ℕ) (bs : List Bool) (hlen : bs.length=digits*Fintype.card F) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, FiniteScalarRounds.stream F c=bs := by
  let get := fun j : Fin (digits*Fintype.card F) => bs[j.val]'(by rw [hlen]; exact j.isLt)
  let c := fun (v : Fin (Fintype.card F)) (i : Fin digits) => get (finProdFinEquiv (i,v))
  have formula (r : Fin (Fintype.card F) → Fin digits → Bool) :
      FiniteScalarRounds.stream F r = List.ofFn fun j : Fin (digits*Fintype.card F) =>
        r (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq r
  have read (r : Fin (Fintype.card F) → Fin digits → Bool) (h : FiniteScalarRounds.stream F r=bs) :
      ∀ i v, r v i=c v i := by
    rw [formula] at h
    intro i v
    let j := finProdFinEquiv (i,v)
    have hj := congrArg (fun l : List Bool => l[j.val]?) h
    rw [List.getElem?_ofFn,dite_eq_left j.isLt,List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)] at hj
    exact (congrArg (fun p : Fin digits × Fin (Fintype.card F) => r p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))).symm.trans
      (Option.some.inj hj)
  refine ⟨c,?_,fun r h => funext fun v => funext fun i => read r h i v⟩
  change FiniteScalarRounds.stream F c=bs
  rw [formula]
  have eq : (fun j : Fin (digits*Fintype.card F) => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)=get := by
    funext j
    exact congrArg get (finProdFinEquiv.apply_symm_apply j)
  rw [eq]
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  rw [List.getElem_ofFn]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
section
/-! # Finite cube words across the three physical task writers

The report counters follow the immutable cube deck. Report guesses occupy
the cell input banks, and supplemental descriptor patches occupy the earlier
sorted geometry. The typed task table follows the deck and publishes its
count at primary word 90. These addresses give exact readback of the earlier
cube operands after all three writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA
open CellPacket.Supplement

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)

/-- The three possible address regions of a lookup input in the actual allocation. -/
def located (frame packet cell deck stop addr : ℕ) : Prop :=
  (∃ j ∈ CubePacket.frameWords, addr=frame+j) ∨
  (packet ≤ addr ∧ addr < cell) ∨ (deck ≤ addr ∧ addr < stop)

/-- The task writers occupy the sorted geometry, received cell suffixes, and
post-deck work space at their actual source and output addresses. -/
structure Placement (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)
    (reports : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
    (supp : ℕ → Batch.Cell) (count packet cell deck stop : ℕ) : Prop where
  frame : tasks.frame=(pub 0).val
  ordered : (pub 0).val+112 ≤ packet ∧ packet ≤ cell ∧ cell ≤ deck ∧ deck ≤ stop
  operands : ∀ a, CubePacket.ReadAt Y pub a → located (pub 0).val packet cell deck stop a
  reportCounts : stop ≤ reports.tails ∧ stop ≤ reports.counters
  reportBits : ∀ row∈rows, cell ≤ row.start ∧ row.start+row.bits.length ≤ deck
  outputs : stop ≤ tasks.calls ∧ stop ≤ tasks.tasks
  patch : ∀ i < count, (pub 0).val+112 ≤ (supp i).layout.tail ∧ (supp i).layout.tail+12 ≤ packet ∧ stop ≤ (supp i).layout.merged

variable {reports : Reports.Layout} {rows : List Reports.Row} {tasks : TypedTaskBuilder.Layout}
variable {supp : ℕ → Batch.Cell} {count packet cell deck stop : ℕ}
variable (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)

omit [Fintype F] in
include placed in
/-- Every actual input word avoids the three report counters, the guessed tail,
the task writer, and all supplemental patches. -/
theorem outside (a : ℕ) (read : CubePacket.ReadAt Y pub a) :
    (∀ row∈rows, row.Outside reports a) ∧ ¬tasks.outputAt a ∧ (∀ i < count, (supp i).Outside a) := by
  obtain ⟨frameBefore,packetBefore,cellBefore,deckBefore⟩ := placed.ordered
  obtain ⟨tails,counters⟩ := placed.reportCounts
  obtain ⟨calls,taskStart⟩ := placed.outputs
  have address := placed.operands a read
  have facts : a < stop ∧ a≠tasks.frame+90 ∧ (a < cell ∨ deck ≤ a) ∧
      (a < (pub 0).val+112 ∨ packet ≤ a) := by
    rw [placed.frame]
    rcases address with ⟨j,hj,rfl⟩|⟨lo,hi⟩|⟨lo,hi⟩
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · omega
  refine ⟨?_,?_,?_⟩
  · intro row inRows
    obtain ⟨lo,hi⟩ := placed.reportBits row inRows
    unfold Reports.Row.Outside
    omega
  · rintro (⟨lo,_⟩|⟨i,hi,ha⟩|ha)
    · omega
    · dsimp only [TypedTaskBuilder.Layout.call] at ha
      omega
    · exact facts.2.1 ha
  · intro i hi
    obtain ⟨lo,upper,merged⟩ := placed.patch i hi
    unfold Batch.Cell.Outside Outside
    omega

include placed in
/-- The three actual output memories preserve every dynamic lookup precondition,
including selector-indexed recipes, after the native task preparations. -/
theorem prepared {m first second : Memory w} (original : CubePacket.Prepared Y pub m)
    (bits : readings first=Reports.image reports rows (readings m))
    (built : readings second=tasks.published (readings first)) :
    CubePacket.Prepared Y pub (Batch.written second supp count) := by
  apply CubePacket.Prepared.transfer Y original
  intro a read
  obtain ⟨re,ta,su⟩ := outside pub Y placed a read
  rw [Batch.preserve second supp (i:=0) (Nat.zero_le _) a (fun i _ hi => su i hi)]
  apply Fin.ext
  change readings second a=readings m a
  rw [built,TypedTaskBuilder.Layout.published,Function.update_of_ne (fun eq => ta (Or.inr (Or.inr eq))),
    tasks.image_outside _ _ le_rfl _ ta,bits,Reports.image_outside _ _ _ re]

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportStart
section
/-! # Public input of the finite field report program

The input records the six-word owned-cell headers, the locations and sizes of
the output arrays, and the separation needed to read all headers in order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA

/-- The initial words and address bounds read by the scalar report preparer. -/
structure Start {w : ℕ} (pub : Arg → Word w) (m : Memory w) (l : Layout) (rows : List Row) : Prop where
  ptr : (pub 0).val = l.frame
  seed : l.Seed rows.length (readings m)
  frame : l.frame+92 < 2^w
  control : l.control+27 < 2^w
  endHeaders : l.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBottomRows
section
/-! # Immutable public row frames at the leaves of the pack history

At a bottom site the repeat record and its grouped incidence ties depend only
on the public grid, its numbering and the copy count. Two shared constant
gates emit their exact tagged words. Extra reserved row slots are disabled
and contribute no scalar payload. The stored order agrees with the original
site program at every genuine owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open private flat_single from OAI.Fused.B0365
open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

/-- Genuine record slots, indexed in their site's original order, plus unused reservations. -/
abbrev Row := (Σ v, Fin (rows v).length) ⊕ Fin holes

/-- The exact scalar tags and values of a live row; no fields are stored for a hole. -/
def fields : Row rows holes → List (Kind × ℕ)
  | .inl ⟨v,i⟩ => marked (rows v)[i.val]
  | .inr _ => []

/-- A scalar bit of an actual frozen row. -/
abbrev Payload := Σ r : Row rows holes, Fin (fields rows holes r).length × Fin width

private noncomputable def siteList := List.ofFn ((Fintype.equivFin V).symm)

private def siteRows (v : V) : List (Row rows holes) :=
  (List.finRange (rows v).length).map (fun i => .inl ⟨v,i⟩)

/-- Static relocation roles and bit locations of the original public record block. -/
noncomputable def schema : Schema (Row rows holes) (Payload rows holes width) where
  rows := (siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr
  tags r := (fields rows holes r).map Prod.fst
  width _ := width
  pin r i j := ⟨r,⟨i.val,by simpa only [List.length_map] using i.isLt⟩,j⟩

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Output assignment for the public schema. Unused row keys are encoded as zero. -/
noncomputable def assignment : Pins (Row rows holes) (Payload rows holes width) d → Bool
  | .inl (.inl _,.inl _) => true
  | .inl (.inr _,.inl _) => false
  | .inl (.inl ⟨v,_⟩,.inr j) => (numberWords d).symm (id v) j
  | .inl (.inr _,.inr _) => false
  | .inr ⟨r,i,j⟩ => (numberWords width).symm (Fin.ofNat (2^width) (fields rows holes r)[i.val].2) j

/-- The real two-gate nonuniform leaf frame with public output wiring. -/
noncomputable def frame {σ : Type*} [Fintype σ] :
    Frame σ (Pins (Row rows holes) (Payload rows holes width) d) :=
  ((Frame.initial (_root_.id : σ → σ)).step (fun b : Bool => .const b)).select (assignment rows holes width id)

/-- Gate count stays two; all published addresses are charged separately as pins. -/
theorem frame_size {σ : Type*} [Fintype σ] : (frame (σ := σ) rows holes width id).size ≤ 2 := by
  have h := Frame.step_size_le (Frame.initial (_root_.id : σ → σ)) (fun b : Bool => .const b) 1
    (fun _ => le_rfl)
  simpa only [frame,Frame.select_size,Frame.initial_size,Fintype.card_bool,Nat.zero_add,Nat.mul_one] using h

/-- Every physical pin has exactly its frozen value on every input to this leaf frame. -/
theorem frame_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (frame rows holes width id).eval x = assignment rows holes width id := by
  funext z
  simp only [frame,Frame.select_eval,Frame.step_eval]
  rfl

/-- Fit of the actual published words in the producer's chosen width. -/
def Fits := ∀ v (r : Record), r ∈ rows v → ∀ z ∈ marked r, z.2 < 2^width

private theorem read_fields (fit : Fits rows width) (r : Row rows holes) :
    (schema rows holes width).read (assignment rows holes width id) r = fields rows holes r := by
  have room (z) (hz : z ∈ fields rows holes r) : z.2 < 2^width := by
    rcases r with ⟨v,i⟩ | h
    · exact fit v _ (List.getElem_mem _) z hz
    · simp [fields] at hz
  apply List.ext_getElem
  · simp [Schema.read,schema]
  · intro j hj hk
    simp only [Schema.read,schema,List.getElem_ofFn,assignment]
    change (((fields rows holes r).map Prod.fst)[j]'(by simpa using hk),value ((numberWords width).symm
      (Fin.ofNat (2^width) (fields rows holes r)[j].2))) = _
    rw [List.getElem_map,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt (room _ (List.getElem_mem hk))]

omit [Fintype V] in
private theorem live_owner (v : V) (i : Fin (rows v).length) :
    owner (assignment rows holes width id) (.inl ⟨v,i⟩) = (id v).val :=
  value_encode (id v)

private theorem at_siteRows (fit : Fits rows width) (u v : V) :
    (siteRows rows holes u).filterMap (fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none) =
    if u=v then (rows v).map marked else [] := by
  by_cases he : u=v
  · subst u
    simp only [siteRows,List.filterMap_map,Function.comp_def,assignment,live_owner,read_fields rows holes width id fit,
      fields,and_self,ite_true]
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun _ _ => rfl)]
    simp only [← List.ofFn_eq_map,List.ofFn_getElem_eq_map]
  · have hn : (id u).val ≠ (id v).val := fun e => he (id.injective (Fin.ext e))
    simp [siteRows,List.filterMap_map,assignment,live_owner,hn,he]

/-- Reading the live rows by owner recovers the original public site-local list,
including exact numeric words, tag positions, empty sites and unused reservations. -/
theorem atSite (fit : Fits rows width) (v : V) :
    (schema rows holes width).atSite (assignment rows holes width id) (id v).val = (rows v).map marked := by
  let pick := fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none
  have skip : ((List.finRange holes).map Sum.inr).filterMap pick = [] := by
    simp [pick,List.filterMap_map,assignment]
  have hflat (vs : List V) :
      (vs.flatMap (siteRows rows holes)).filterMap pick =
        vs.flatMap (fun u => if u=v then (rows v).map marked else []) := by
    induction vs with
    | nil => rfl
    | cons u vs ih => simp only [List.flatMap_cons,List.filterMap_append,at_siteRows rows holes width id fit u v,ih,pick]
  change (((siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr).filterMap pick) = _
  rw [List.filterMap_append,skip,List.append_nil,hflat]
  have nd : (siteList (V := V)).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective
  have mem : v ∈ siteList (V := V) := List.mem_ofFn.mpr ⟨(Fintype.equivFin V) v,Equiv.symm_apply_apply ..⟩
  exact (flat_single _ v (fun _ => (rows v).map marked) nd).trans (ite_eq_left mem)

/-- The actual frame satisfies the frozen-tape interface at birth, before any
adaptive parallel placement or shortening step. -/
theorem image {σ : Type*} [Fintype σ] (fit : Fits rows width) (x : σ → Bool)
    (states : V → Site) (same : ∀ v, (states v).rows = rows v) :
    (schema rows holes width).Image ((frame rows holes width id).eval x) (id.trans Fin.valEmbedding) states := by
  rw [frame_eval]
  constructor
  · intro r _ active
    rcases r with ⟨v,i⟩ | h
    · exact ⟨v,live_owner rows holes width id v i⟩
    · cases active
  · intro v
    rw [same]
    exact atSite rows holes width id fit v

/-- Number of frozen slots in the padded static representation. -/
theorem card_rows : Fintype.card (Row rows holes) = (∑ v, (rows v).length)+holes := by
  simp [Row]

/-- Each real scalar has the chosen bit width. Disabled reservations have no payload. -/
theorem card_payload :
    Fintype.card (Payload rows holes width) = (∑ r : Row rows holes, (fields rows holes r).length)*width := by
  simp only [Payload,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Finset.sum_mul]

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRekey
section
/-! # Translation of the frozen rows to a successor site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B V T : Type*} {d d' n : ℕ} (S : Schema R B)

/-- An immutable block contributes an ordered sequence of marked records at each real site.
Its row order and relocation fields remain visible before the block is appended. -/
structure Schema.Block (x : Pins R B d → Bool) (key : V → ℕ) (records : V → List (List (Kind × ℕ))) : Prop where
  /-- Every enabled physical row is owned by a real site. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = key v
  /-- A stable scan gives every individual record, in the order of its marked fields. -/
  atSite : ∀ v, S.atSite x (key v) = records v

variable {x : Pins R B d → Bool} {key : V → ℕ} {records : V → List (List (Kind × ℕ))}

/-- Keys outside the true site's image have no record, including keys in unused rectangle slots. -/
theorem Schema.Block.fresh (h : S.Block x key records) (a : ℕ) (outside : ∀ v, key v ≠ a) :
    S.atSite x a = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  by_cases enabled : x (.inl (r,.inl ())) = true
  · obtain ⟨v,hv⟩ := h.owners r hr enabled
    simp [enabled,hv,outside]
  · simp [enabled]

variable [Fintype R] [Fintype B] (old : Fin n ↪ Fin (2^d)) (new : Fin n ↪ Fin (2^d'))

private noncomputable def keys : Frame (Pins R B d) (R × Fin d') :=
  PackedLookup.lookup (layout (Fin n) R) old (fun v => fixed (new v)) (fun r j => .input (.inl (r,.inr j)))

private def rekeyPin : Pins R B d' → Pins R B d ⊕ (R × Fin d')
  | .inl (r,.inl ()) => .inl (.inl (r,.inl ()))
  | .inl (r,.inr j) => .inr (r,j)
  | .inr b => .inl (.inr b)

/-- Translate all physical owner words in one batch. Presence bits and the immutable payload
are forwarded directly, including fields whose stored width differs from the new key width. -/
noncomputable def rekey : Frame (Pins R B d) (Pins R B d') :=
  (keys (R := R) (B := B) old new).withInput.select rekeyPin

/-- Size of the stable site-key translation for a single inherited rectangle. -/
theorem rekey_size : (rekey (R := R) (B := B) old new).size ≤ lookupCost n (Fintype.card R) d d' := by
  have h := queries_size (layout (Fin n) R) (fun u => fixed (σ := Pins R B d) (old u))
    (fun u => fixed (new u)) (fun r j => .input (.inl (r,.inr j)))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [rekey,Frame.select_size,Frame.withInput_size,keys,PackedLookup.lookup,lookupCost,Fintype.card_fin,
    Nat.mul_one] using h

private theorem owner_rekey (z : Pins R B d → Bool) (r : R) (v : Fin n) (hv : owner z r = (old v).val) :
    owner ((rekey old new).eval z) r = (new v).val := by
  simp only [owner,rekey,Frame.select_eval,rekeyPin,Frame.withInput_eval_inr,keys]
  let request := fun (a : R) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (Sum.inl (a,Sum.inr j)) : VPVNP.VerifierNetwork.Expr (Pins R B d))
  have h := PackedLookup.lookup_value (layout (Fin n) R) old (fun u => fixed (new u)) request z r v hv
  exact h.trans (fixed_value z _)

/-- Translating the owner keys preserves every per-site list and all its record boundaries.
Only true owners are required to have valid old keys. -/
theorem Schema.Block.rekey {sites : V ↪ Fin n} (h : S.Block x (fun v => (old (sites v)).val) records) :
    S.Block ((FrozenTape.rekey old new).eval x) (fun v => (new (sites v)).val) records := by
  constructor
  · intro r hr active
    obtain ⟨v,hv⟩ := h.owners r hr (by simpa [FrozenTape.rekey,rekeyPin] using active)
    exact ⟨v,owner_rekey old new _ r _ hv⟩
  · intro v
    rw [← h.atSite v,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    have active : (FrozenTape.rekey old new).eval x (.inl (r,.inl ())) = x (.inl (r,.inl ())) := by
      simp [FrozenTape.rekey,rekeyPin]
    have read : S.read ((FrozenTape.rekey old new).eval x) r = S.read x r := by
      simp [Schema.read,FrozenTape.rekey,rekeyPin]
    by_cases en : x (.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := h.owners r hr en
      simp only [active,en,true_and,owner_rekey old new _ r _ hu,hu,Fin.val_inj,new.injective.eq_iff,
        old.injective.eq_iff,read]
    · simp [active,en]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeSections
section
/-! # Composing complete public record sections of the saved node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A publicly addressed portion of a physical site's row list. Empty sections
are allowed; enabled records always name actual sites. -/
abbrev Schema.Section (x : Pins R B d → Bool) (id : V ↪ ℕ) (rows : V → List Record) : Prop :=
  S.Block x id fun v => (rows v).map marked

/-- A complete initial or retained public site tape is already a physical section. -/
theorem Schema.Image.toSection {x : Pins R B d → Bool} {id : V ↪ ℕ} {sites : V → Site}
    (h : S.Image x id sites) : S.Section x id (fun v => (sites v).rows) := ⟨h.owners,h.records⟩

/-- When the section's row list is the actual installed private program's directory,
the same public pins certify the complete tape at this node. -/
theorem Schema.Section.image {x : Pins R B d → Bool} {id : V ↪ ℕ} {rows : V → List Record}
    (h : S.Section x id rows) (sites : V → Site) (records : ∀ v, rows v = (sites v).rows) :
    S.Image x id sites := ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked) (records v))⟩

/-- Chronological appends preserve both exact row lists and absence of active phantom owners. -/
theorem Schema.Section.append {x : Pins R B d → Bool} {y : Pins R' B' d → Bool} {id : V ↪ ℕ}
    {rows cols : V → List Record} (hx : S.Section x id rows) (hy : T.Section y id cols) :
    (S.append T).Section (Sum.elim x y ∘ appendPin) id (fun v => rows v ++ cols v) := by
  constructor
  · rintro (r|r) hr ha
    · have present : r ∈ S.rows := by simpa [Schema.append] using hr
      exact hx.owners r present ha
    · have present : r ∈ T.rows := by simpa [Schema.append] using hr
      exact hy.owners r present ha
  · intro v
    rw [S.append_at,hx.atSite,hy.atSite,List.map_append]

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

/-- The actual Boolean append instruction realizes the concatenation of its two
verified source sections on exactly the same input assignment. -/
theorem appendFrame_section (f : Frame σ (Pins R B d)) (g : Frame σ (Pins R' B' d)) (x : σ → Bool)
    (id : V ↪ ℕ) (rows cols : V → List Record) (hf : S.Section (f.eval x) id rows) (hg : T.Section (g.eval x) id cols) :
    (S.append T).Section ((appendFrame f g).eval x) id (fun v => rows v ++ cols v) := by
  have eval : (appendFrame f g).eval x = Sum.elim (f.eval x) (g.eval x) ∘ appendPin := by
    funext z
    rcases z with ⟨(r|r),j⟩ | (b|b) <;> simp [appendFrame,appendPin]
  rw [eval]
  exact hf.append _ _ hg

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordEmitter
section
/-! # Immutable numeric records of the exterior sewing stage

Each positive maximal interval enables exactly one six-word clamp or nine-word
equality. Both possibilities read the same scalar bank. Old input positions
are relative to the work prefix and successor inputs follow the whole old site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open private zero_value from OAI.Fused.B0330x0
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An interval ordinal and a choice of the clamp or equality record. -/
abbrev Row (n : ℕ) := Fin n × Bool
/-- A bit in one of the nine record words reserved at an interval ordinal. -/
abbrev Payload (n w : ℕ) := Fin n × Fin 9 × Fin w
/-- The fragment pins and the work and total-size words supplied for each interval. -/
abbrev Input (n w : ℕ) := Fragment.Pin n w ⊕ (Fin n × Bool × Fin w)

private def count (sourced : Bool) := if sourced then 9 else 6

private theorem count_le (b : Bool) : count b ≤ 9 := by cases b <;> decide

private def tags (b : Bool) := List.ofFn fun k : Fin (count b) => Layer.kind (k.castLE (count_le b))

/-- The two fixed row shapes at each interval ordinal share their physical nine-word bank. -/
def schema (n w : ℕ) : Schema (Row n) (Payload n w) where
  rows := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  tags r := tags r.2
  width _ := w
  pin r i j := (r.1,⟨i.val,by have h : i.val < (tags r.2).length := i.isLt; simp only [tags,List.length_ofFn] at h; exact h.trans_le (count_le _)⟩,j)

variable {n w : ℕ}

private def lit (a : ℕ) (j : Fin w) : Expr (Input n w) := .const (a.testBit (w-1-j.val))

private def raw (i : Fin n) (k : Fin 4) (j : Fin w) : Expr (Input n w) := .input (.inl (i,.inr (k,j)))

private def plus (i : Fin n) (b : Bool) (k : Fin 4) :=
  addWord (fun j : Fin w => (.input (.inr (i,b,j)) : Expr (Input n w))) (raw i k)

private def scalar (i : Fin n) (k : Fin 9) (j : Fin w) : Expr (Input n w) :=
  ![.and (.input (.inl (i,.inl true))) (lit 1 j),lit 1 j,raw i 2 j,plus i false 1 j,
    lit 0 j,lit 1 j,plus i true 3 j,lit 0 j,lit 1 j] k

private def expr : Pins (Row n) (Payload n w) w → Expr (Input n w)
  | .inl ((i,b),.inl ()) => .and (.input (.inl (i,.inl false))) (if b then .input (.inl (i,.inl true))
      else .not (.input (.inl (i,.inl true))))
  | .inl ((i,_),.inr j) => raw i 0 j
  | .inr (i,k,j) => scalar i k j

/-- The actual Boolean field emitter on the interval frame and the two looked-up prefix words. -/
noncomputable def frame (n w : ℕ) := (Frame.initial (id : Input n w → _)).step (expr (n:=n) (w:=w))

private theorem eval_expr (x : Input n w → Bool) (r) : (frame n w).eval x r = (expr r).eval x := by
  have hid : (Frame.initial (id : Input n w → _)).eval x = x := funext (Frame.initial_eval id x)
  simp only [frame,Frame.step_eval,hid]

private theorem plus_size (i : Fin n) (b : Bool) (k : Fin 4) (j : Fin w) :
    (plus i b k j).size ≤ 16*w+22 := sumWord_size_le false _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) _

/-- Every output has a direct bounded formula. Neither widths nor site capacities index gates. -/
theorem frame_size : (frame n w).size ≤ (2*n*(1+w)+9*n*w)*(16*w+22) := by
  have hb (r) : (expr (n:=n) (w:=w) r).size ≤ 16*w+22 := by
    rcases r with ⟨⟨i,b⟩,u | j⟩ | ⟨i,k,j⟩
    · cases u; cases b <;> simp [expr,StatementCircuit.Expr.size]
    · change 1 ≤ _; omega
    · fin_cases k <;> first | exact plus_size .. | (change 1 ≤ _; omega) | (change 3 ≤ _; omega)
  have h := Frame.step_size_le (Frame.initial (id : Input n w → _)) expr _ hb
  simpa only [frame,Frame.initial_size,zero_add,Pins,Row,Payload,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,Nat.mul_comm 2 n,Nat.mul_comm 9 n,Nat.mul_assoc] using h

/-- The active slot has exactly the observed opcode. -/
theorem flag (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    (frame n w).eval x (.inl ((i,b),.inl ())) = true ↔
      Fragment.active (x ∘ Sum.inl) i = true ∧ x (.inl (i,.inl true)) = b := by
  cases b <;> simp [eval_expr,expr,Fragment.active,StatementCircuit.Expr.eval]

/-- Both fixed opcode candidates carry the same actual physical site number. -/
theorem owner_eq (x : Input n w → Bool) (i : Fin n) (b : Bool) :
    owner ((frame n w).eval x) (i,b) = (Fragment.parse (x ∘ Sum.inl) i).site := by
  simp [owner,eval_expr,expr,raw,Fragment.parse,Fragment.parseRow,Fragment.word,StatementCircuit.Expr.eval]

private theorem raw_value (x : Input n w → Bool) (i : Fin n) (k : Fin 4) :
    wordValue x (raw i k) = Fragment.word (fun j => x (.inl (i,j))) k := rfl

private theorem lit_value (x : Input n w → Bool) (a : ℕ) (h : a < 2^w) : wordValue x (lit a) = a :=
  (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt h)

private def baseWord (x : Input n w → Bool) (i : Fin n) (b : Bool) := value fun j => x (.inr (i,b,j))

private theorem plus_value (x : Input n w → Bool) (i : Fin n) (b : Bool) (k : Fin 4)
    (fit : baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k < 2^w) :
    wordValue x (plus i b k) = baseWord x i b + Fragment.word (fun j => x (.inl (i,j))) k :=
  addWord_value _ _ _ fit

private theorem scalar_values (x : Input n w → Bool) (i : Fin n) (s : Site)
    (hw : baseWord x i false = s.work) (he : baseWord x i true = s.size)
    (one : 1 < 2^w) (oldFit : s.work + Fragment.word (fun j => x (.inl (i,j))) 1 < 2^w)
    (newFit : x (.inl (i,.inl true)) = true → s.size + Fragment.word (fun j => x (.inl (i,j))) 3 < 2^w)
    (c : Fin 9) (valid : c.val < count (x (.inl (i,.inl true)))) :
    let z := Fragment.word fun j => x (.inl (i,j))
    value (fun j => (frame n w).eval x (.inr (i,c,j))) =
      ![Bool.toNat (x (.inl (i,.inl true))),1,z 2,s.work+z 1,0,1,s.size+z 3,0,1] c := by
  intro z
  simp only [eval_expr,expr]
  have old := plus_value x i false 1 (by rwa [hw])
  rw [hw] at old
  have h0 := lit_value x 0 (Nat.two_pow_pos _)
  have h1 := lit_value x 1 one
  have op : wordValue x (fun j => scalar i 0 j) = (x (.inl (i,.inl true))).toNat := by
    cases h : x (.inl (i,.inl true)) with
    | false => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.false_and,Bool.toNat_false] using (zero_value w)
    | true => simpa only [wordValue,scalar,Matrix.cons_val_zero,StatementCircuit.Expr.eval,h,
        Bool.true_and,Bool.toNat_true] using h1
  cases hs : x (.inl (i,.inl true)) with
  | false =>
    have hk : c.val < 6 := by simpa [hs,count] using valid
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | rfl | (exfalso; exact (by decide : ¬ (6:ℕ) < 6) hk)
  | true =>
    have new := plus_value x i true 3 (by rw [he]; exact newFit hs)
    rw [he] at new
    fin_cases c <;> first | exact op.trans (congrArg Bool.toNat hs) | exact h0 | exact h1 | exact old | exact new | rfl

private theorem canonical (b : Bool) (s : Site) (start wid new : ℕ) :
    List.ofFn (fun k : Fin (count b) =>
      (Layer.kind (k.castLE (count_le b)),![b.toNat,1,wid,s.work+start,0,1,s.size+new,0,1] (k.castLE (count_le b)))) =
      marked (Interval.record s ⟨start,wid,if b then some new else none⟩) := by cases b <;> rfl

/-- The immutable six or nine words and both address relocation positions describe the
actual selected interval of the retained site's input. Only a live source needs a fitting target. -/
theorem read (x : Input n w → Bool) (i : Fin n) (s : Site) (one : 1 < 2^w)
    (hw : value (fun j => x (.inr (i,false,j))) = s.work)
    (he : value (fun j => x (.inr (i,true,j))) = s.size)
    (oldFit : s.work + (Fragment.parse (x ∘ Sum.inl) i).run.oldStart < 2^w)
    (newFit : ∀ j ∈ (Fragment.parse (x ∘ Sum.inl) i).run.source, s.size+j < 2^w) :
    (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
      marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s) := by
  let b := x (.inl (i,.inl true))
  let z := Fragment.word (fun j => x (.inl (i,j)))
  have target : b = true → s.size + z 3 < 2^w := by
    intro h
    apply newFit
    change z 3 ∈ (if b then some (z 3) else none)
    simp [h]
  change _ = marked (Interval.record s ⟨z 1,z 2,if b then some (z 3) else none⟩)
  rw [← canonical b s,Schema.read]
  apply List.ext_getElem
  · simp [schema,tags,b]
  · intro j hj hj'
    simp only [schema,List.getElem_ofFn,tags] at *
    have hlt : j < count b := by simpa using hj'
    let c : Fin 9 := ⟨j,hlt.trans_le (count_le b)⟩
    apply Prod.ext
    · change (List.ofFn _)[j]' _ = _
      rw [List.getElem_ofFn]
    · exact scalar_values x i s hw he one oldFit target c hlt

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordSection
section
/-! # The exterior sewing records at each physical site

A site-keyed scan of the immutable output visits exactly the enabled opcode of
each interval. Appending this section to the predecessor tape produces the
full directory of the retained, sewn private site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

/-- Stable interval list at one sparse physical site number. -/
def runsAt (xs : List Fragment.Parsed) (key : ℕ) :=
  xs.filterMap fun p => if p.site=key then some p.run else none

private def decode {n w : ℕ} (x : Input n w → Bool) (i : Fin n) :=
  if Fragment.active (x ∘ Sum.inl) i then some (Fragment.parse (x ∘ Sum.inl) i) else none

private theorem mem_run (x : Input n w → Bool) (key : ℕ) (i : Fin n)
    (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = key) :
    (Fragment.parse (x ∘ Sum.inl) i).run ∈ runsAt (Fragment.list (x ∘ Sum.inl)) key := by
  refine List.mem_filterMap.mpr ⟨Fragment.parse (x ∘ Sum.inl) i,List.mem_filterMap.mpr ⟨i,List.mem_finRange _,?_⟩,?_⟩
  · simp [live]
  · simp [same]

private theorem atKey (x : Input n w → Bool) (key : ℕ) (s : Site)
    (correct : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → (Fragment.parse (x ∘ Sum.inl) i).site=key →
      (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) = marked ((Fragment.parse (x ∘ Sum.inl) i).run.record s)) :
    (schema n w).atSite ((frame n w).eval x) key =
      (runsAt (Fragment.list (x ∘ Sum.inl)) key).map (fun p => marked (p.record s)) := by
  let get (r : Row n) := if (frame n w).eval x (.inl (r,.inl ())) ∧ owner ((frame n w).eval x) r = key
    then some ((schema n w).read ((frame n w).eval x) r) else none
  have loop (xs : List (Fin n)) : (xs.flatMap (fun i => [(i,false),(i,true)])).filterMap get =
      (runsAt (xs.filterMap (decode x)) key).map (fun p => marked (p.record s)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,List.filterMap_append,ih]
      by_cases live : Fragment.active (x ∘ Sum.inl) i = true
      · by_cases same : (Fragment.parse (x ∘ Sum.inl) i).site = key
        · have word := correct i live same
          cases h : x (.inl (i,.inl true)) <;>
            simp [get,flag,owner_eq,live,same,h,decode,runsAt] at word ⊢ <;> exact word
        · simp [get,flag,owner_eq,live,same,decode,runsAt]
      · simp [get,flag,owner_eq,live,decode,runsAt]
  exact loop (List.finRange n)

/-- On a genuine ordered interval frame, all scalar words, row boundaries and attained
site owners of the physical section agree with the actual maximal reconstruction runs. -/
theorem frame_section (x : Input n w → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (owners : ∀ i, Fragment.active (x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (x ∘ Sum.inl) i).site = id v)
    (rows : ∀ v, runsAt (Fragment.list (x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (x ∘ Sum.inl) i).site = id v → ∀ b,
      value (fun j => x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (schema n w).Section ((frame n w).eval x) id (fun v => (intervals (source v)).map (Interval.record (prior v))) := by
  constructor
  · rintro ⟨i,b⟩ _ en
    rw [owner_eq]
    exact owners i ((flag x i b).mp en).1
  · intro v
    have correct (i : Fin n) (live : Fragment.active (x ∘ Sum.inl) i = true) (same : (Fragment.parse (x ∘ Sum.inl) i).site = id v) :
        (schema n w).read ((frame n w).eval x) (i,x (.inl (i,.inl true))) =
          marked ((Fragment.parse (x ∘ Sum.inl) i).run.record (prior v)) := by
      let p := (Fragment.parse (x ∘ Sum.inl) i).run
      have hp : p ∈ intervals (source v) := rows v ▸ mem_run x (id v) i live same
      have bounds := intervals_cover (source v)
      have h₁ := bounds.oldFit p hp
      have h₂ := fit v
      apply read x i (prior v) one (bases i v same false) (bases i v same true)
      · change (prior v).work + p.oldStart < 2^w
        change (prior v).work+(prior v).incoming+size v < 2^w at h₂
        omega
      · intro j hj
        have h₃ := bounds.newFit p hp j (by simpa only [Option.mem_def] using hj)
        omega
    rw [atKey x (id v) (prior v) correct,rows,List.map_map]
    rfl

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

/-- Appending the actual site-local interval payload gives exactly the new private
site history, including both older observations and every sewn stage descriptor. -/
theorem append_image (S : Schema R B) (hist : Frame σ (Pins R B w)) (src : Frame σ (Input n w))
    (x : σ → Bool) (id : V ↪ ℕ) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
    (old : S.Image (hist.eval x) id prior)
    (owners : ∀ i, Fragment.active (src.eval x ∘ Sum.inl) i = true → ∃ v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v)
    (rows : ∀ v, runsAt (Fragment.list (src.eval x ∘ Sum.inl)) (id v) = intervals (source v))
    (bases : ∀ i v, (Fragment.parse (src.eval x ∘ Sum.inl) i).site=id v → ∀ b,
      value (fun j => src.eval x (.inr (i,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size + size v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((appendFrame hist ((frame n w).subst src)).eval x) id
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have h := frame_section (src.eval x) id prior size source owners rows bases fit one
  have ev : ((frame n w).subst src).eval x = (frame n w).eval (src.eval x) := funext fun z => Frame.subst_eval _ _ _ _
  rw [←ev] at h
  have full := appendFrame_section S (schema n w) hist ((frame n w).subst src) x id _ _ (old.toSection S) h
  exact full.image _ _ (fun v => (stage_rows ..).symm)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordTags
section
/-! # Recovering the immutable public row format from its relocation tags -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
open private plain port route from OAI.Fused.B0349x0

/-- Public constructor and fixed arities of the canonical compact record. -/
inductive Shape where
  | zero | equal | box
  | profile (hist routes : ℕ)
  deriving DecidableEq

/-- Shape of the actual mathematical row, with histogram and route arities. -/
def shape : Record → Shape
  | .zero .. => .zero
  | .equal .. => .equal
  | .box .. => .box
  | .profile _ _ _ h rs => .profile h.length rs.length

private def routeTags : List Kind := [.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- There is one address at the selector and two per route in a profile.
All other public scalar roles, including histogram entries, are immutable. -/
def Shape.tags : Shape → List Kind
  | .zero => [.plain,.plain,.plain,.bitAddress,.plain,.plain]
  | .equal => [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]
  | .box => [.plain,.boxID,.bitAddress,.plain,.plain]
  | .profile h r => [.plain,.plain,.bitAddress,.plain,.plain,.plain,.plain] ++
      List.replicate h .plain ++ [.plain] ++ (List.replicate r routeTags).flatten

private theorem route_tags (r : Route) : (route r).map Prod.fst = routeTags := rfl

/-- The previously verified frozen-site scalar annotation is exactly this fixed format. -/
theorem marked_tags (r : Record) : (marked r).map Prod.fst = (shape r).tags := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have routes : (rs.flatMap route).map Prod.fst = (List.replicate rs.length routeTags).flatten := by
      simp only [List.map_flatMap,route_tags]
      rw [List.flatMap_def]
      simp
    simp [marked,shape,Shape.tags,List.map_append,plain,port,List.map_map,Function.comp_def,routes]

private theorem route_count (n : ℕ) :
    (List.replicate n routeTags).flatten.count Kind.bitAddress = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih]
    change 2+2*n = 2*(n+1)
    omega

private theorem plain_count (n : ℕ) : (List.replicate n Kind.plain).count Kind.bitAddress = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.count_cons]
    exact ih

/-- One public format decoder, evaluated only on the immutable relocation
tags. It does not inspect any numerical operands, including private strings. -/
def decodeShape (tags : List Kind) : Shape :=
  if tags[1]? = some .boxID then .box
  else if tags[2]? = some .bitAddress then
    let r := (tags.count .bitAddress-1)/2
    .profile (tags.length-8-8*r) r
  else if tags.length=6 then .zero else .equal

/-- Every legal canonical sparse format is decoded correctly, including empty
histograms and empty route lists. -/
theorem decode_tags (s : Shape) : decodeShape s.tags = s := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    let ts := (Shape.profile h r).tags
    have len : ts.length = 8+h+8*r := by simp [ts,Shape.tags,routeTags,Nat.mul_comm]; omega
    have count : ts.count .bitAddress = 1+2*r := by
      simp only [ts,Shape.tags,List.count_append,plain_count,route_count]
      rfl
    have first : ts[1]? = some .plain := rfl
    have third : ts[2]? = some .bitAddress := rfl
    change decodeShape ts = _
    rw [decodeShape]
    simp only [first,third,reduceCtorEq,Option.some.injEq,ite_false,ite_true,count,len]
    congr 1 <;> omega

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryRecordPositions
section
/-! # Positional public operands for every frozen sparse row constructor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open CellSparse Word Inherited
variable {I : Type*}

private def portAt (f : ℕ → WidthExpr I) (i : ℕ) : PortCode I := ⟨f i,f (i+1),f (i+2)⟩

private def routeAt (f : Fin 8 → WidthExpr I) : RouteCode I :=
  ⟨f 0,f 1,⟨f 2,f 3,f 4⟩,⟨f 5,f 6,f 7⟩⟩

/-- Each stored scalar is connected at its literal packet ordinal. In a
profile the histogram starts at seven and each complete route has eight fields. -/
def Shape.code (s : Shape) (f : ℕ → WidthExpr I) : RecordCode I :=
  match s with
  | .zero => .zero (f 1) (f 2) (portAt f 3)
  | .equal => .equal (f 1) (f 2) (portAt f 3) (portAt f 6)
  | .box => .box (f 1) (f 2) (f 3) (f 4)
  | .profile h n => .profile (f 1) (portAt f 2) (f 5) (List.ofFn fun j : Fin h => f (7+j.val))
      (List.ofFn fun i : Fin n => routeAt (fun j => f (8+h+i.val*8+j.val)))

private theorem routeAt_read (f : Fin 8 → WidthExpr I) (x : I → ℕ) (r : Route)
    (h : ∀ j, (f j).eval x = (Packet.route r)[j.val]?.getD 0) : (routeAt f).read x = r := by
  simp only [routeAt,RouteCode.read,PortCode.read,h]
  cases r with
  | mk t l a b => cases a; cases b; rfl

private theorem block_field {A B : Type*} (xs : List A) (block : A → List B) (n : ℕ)
    (size : ∀ a, (block a).length=n) (i : Fin xs.length) (j : Fin n) :
    (xs.flatMap block)[i.val*n+j.val]? = (block xs[i.val])[j.val]? := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
    refine Fin.cases ?_ (fun b => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [size]; exact j.isLt)]
    · simp only [Fin.val_succ,List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [size]; omega),size]
      convert ih b using 2; omega

/-- The positional wire template reconstructs the complete true row from its
canonical scalar fields, in particular every histogram and both ports of each route. -/
theorem code_read (r : Record) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (fields : ∀ j, (f j).eval x = (Packet.record r)[j]?.getD 0) :
    ((shape r).code f).read x = r := by
  cases r with
  | zero n w p => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases p; rfl
  | equal n w a b => simp only [shape,Shape.code,portAt,RecordCode.read,PortCode.read,fields]; cases a; cases b; rfl
  | box i b n d => simp only [shape,Shape.code,RecordCode.read,fields]; rfl
  | profile n p w hist rs =>
    let r := Record.profile n p w hist rs
    let lead := [3,n,p.base,p.copyStride,p.laneStride,w,hist.length]
    have data : Packet.record r = lead++hist++([rs.length]++rs.flatMap Packet.route) := by
      simp [r,lead,Packet.record,Packet.port,Packet.vector,Packet.fieldList]
    have hHist (i : Fin hist.length) : (f (7+i.val)).eval x = hist[i.val] := by
      rw [fields]
      change ((Packet.record r)[7+i.val]?).getD 0 = _
      rw [data,List.append_assoc,List.getElem?_append_right (by simp [lead]),show 7+i.val-lead.length=i.val by simp [lead],
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    have histogram : (List.ofFn fun j : Fin hist.length => f (7+j.val)).map (WidthExpr.eval x) = hist := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact hHist ⟨j,h⟩
    have hRoute (i : Fin rs.length) (j : Fin 8) :
        (f (8+hist.length+i.val*8+j.val)).eval x = (Packet.route rs[i.val])[j.val]?.getD 0 := by
      rw [fields]
      change ((Packet.record r)[8+hist.length+i.val*8+j.val]?).getD 0 = _
      rw [data,List.getElem?_append_right (by simp [lead]; omega)]
      have ix : 8+hist.length+i.val*8+j.val-(lead++hist).length = 1+(i.val*8+j.val) := by simp [lead]; omega
      rw [ix,List.getElem?_append_right (by simp),show 1+(i.val*8+j.val)-[rs.length].length=i.val*8+j.val by simp,
        block_field rs Packet.route 8 (fun _ => rfl) i j]
    have routes : (List.ofFn fun i : Fin rs.length => routeAt (fun j => f (8+hist.length+i.val*8+j.val))).map
        (RouteCode.read x) = rs := by
      apply List.ext_getElem
      · simp
      · intro j hj h; simp only [List.getElem_map,List.getElem_ofFn]; exact routeAt_read _ x rs[j] (hRoute ⟨j,h⟩)
    simp only [shape,Shape.code,RecordCode.read,portAt,PortCode.read,fields,histogram,routes]
    cases p
    rfl

/-- A fixed physical scalar pin of the immutable tagged row, with zero outside
its public extent. -/
def fieldOf (ts : List Kind) (pin : Fin ts.length → I) (n : ℕ) : WidthExpr I :=
  if h : n<ts.length then .field (pin ⟨n,h⟩) else .const 0

/-- A complete schema for a row coming from the chronological native history
tape. It depends only on immutable relocation tags and the actual stored pins. -/
def fromTags (ts : List Kind) (pin : Fin ts.length → I) : RecordCode I :=
  (decodeShape ts).code (fieldOf ts pin)

/-- Any stored array with the real tagged scalar sequence of a mathematical
row yields exactly that row, including when different roles have equal values. -/
theorem fromTags_read (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ) (r : Record)
    (trueRow : List.ofFn (fun i : Fin ts.length => (ts[i.val],x (pin i))) = marked r) :
    (fromTags ts pin).read x = r := by
  have tagged := congrArg (List.map Prod.fst) trueRow
  simp only [List.map_ofFn,Function.comp_def,marked_tags,List.ofFn_getElem] at tagged
  have hwords : (marked r).map Prod.snd = Packet.record r := by
    have h := marked_move 0 0 r
    have move (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by cases a with | mk t v => cases t <;> simp [Kind.move]
    rw [show (fun a : Kind × ℕ => a.1.move 0 0 a.2) = Prod.snd from funext move] at h
    have zero : (r.shift 0).rebaseBox 0=r := by
      cases r with
      | zero n w p => cases p; simp [Record.shift,Port.shift,Record.rebaseBox]
      | equal n w p q => cases p; cases q; simp [Record.shift,Port.shift,Record.rebaseBox]
      | box => simp [Record.shift,Record.rebaseBox]
      | profile n p w h rs =>
        cases p
        have rt (u : Route) : u.shift 0 = u := by cases u; simp [Route.shift,Port.shift]
        simp [Record.shift,Record.rebaseBox,Port.shift,rt]
    simpa only [zero] using h
  have vals := congrArg (List.map Prod.snd) trueRow
  simp only [List.map_ofFn,Function.comp_def,hwords] at vals
  unfold fromTags
  rw [(congrArg decodeShape tagged).trans (decode_tags (shape r))]
  apply code_read
  intro j
  have hv := congrArg (fun xs : List ℕ => xs[j]?.getD 0) vals
  by_cases h : j<ts.length <;> simpa [fieldOf,h,WidthExpr.eval,List.getElem?_ofFn] using hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryRead
section
/-! # Recovering complete typed site programs from the actual frozen history image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse BankPacket Word ParseBatchSort
variable {R B V I : Type*} {d : ℕ}

/-- Native record slots selected by their actual enable and owner, in the
same chronological order as the immutable source rectangle. -/
def Schema.selected (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) : List R :=
  S.rows.filter fun r => x (.inl (r,.inl ())) && decide (owner x r=k)

/-- The selected real records are precisely the stored image of this site. -/
theorem Schema.selected_read (S : Schema R B) (x : Pins R B d → Bool) (k : ℕ) :
    (S.selected x k).map (S.read x) = S.atSite x k := by
  unfold Schema.selected Schema.atSite
  generalize S.rows = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    cases h : x (.inl (r,.inl ())) <;> by_cases live : owner x r=k <;> simp [h,live,ih]

/-- One physical source scalar of the history's stored numerical tape. -/
def Schema.scalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (i : Fin (S.tags r).length) :=
  value fun j => x (.inr (S.pin r i j))

/-- The actual fixed typed record decoded on these numerical source operands. -/
def Schema.typed (S : Schema R B) (x : Pins R B d → Bool) (r : R) : Record :=
  (Stored.fromTags (S.tags r) id).read (S.scalar x r)

private theorem map_pair {A Q U : Type*} (f : R → A) (g : Q → A) (p : R → U) (q : Q → U)
    (h : ∀ a b, f a=g b → p a=q b) (xs : List R) (ys : List Q)
    (equal : xs.map f=ys.map g) : xs.map p=ys.map q := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at equal
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at equal ⊢
      exact ⟨h a b equal.1,ih ys equal.2⟩

/-- A true selected tagged row section determines its entire typed record list. -/
theorem Schema.typed_section (S : Schema R B) (x : Pins R B d → Bool) (key : ℕ) (rows : List Record)
    (physical : S.atSite x key = rows.map marked) : (S.selected x key).map (S.typed x) = rows := by
  have reads := (S.selected_read x key).trans physical
  simpa only [List.map_id] using
    map_pair (S.read x) marked (S.typed x) id
      (fun r a h => Stored.fromTags_read (S.tags r) id (S.scalar x r) a h) _ _ reads

/-- The complete program of every live site is read from the literal history
output, including all prior birth, terminal-hook, retained and subdivision rows.
The image assumption is the one proved inductively by the shared tape producer. -/
theorem Schema.typed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) :
    (S.selected x (names v)).map (S.typed x) = (states v).rows := by
  exact S.typed_section x (names v) _ (image.records v)

/-- The actual typed row section after final physical bit and merged-box prefixes
are applied to every historical row of this site. -/
theorem Schema.placed_atSite (S : Schema R B) (x : Pins R B d → Bool) (names : V ↪ ℕ)
    (states : V → Site) (image : S.Image x names states) (v : V) (off idx : ℕ) :
    (S.selected x (names v)).map (fun r => ((S.typed x r).shift off).rebaseBox idx) =
      (states v).placedRows off idx := by
  rw [Site.placedRows,←S.typed_atSite x names states image v]
  simp only [List.map_map,Function.comp_def]

/-- The per-row typed geometry formula may use any finite shared scalar alphabet.
Only true immutable numerical fields and the two final prefixes enter this computation. -/
theorem Schema.placed_code (S : Schema R B) (x : Pins R B d → Bool) (r : R) (pin : Fin (S.tags r).length → I)
    (args : I → ℕ) (off idx : WidthExpr I) (scalar : ∀ j, args (pin j)=S.scalar x r j)
    (a : Record) (trueRow : S.read x r = marked a) :
    ((Stored.fromTags (S.tags r) pin).placed off idx).read args = (a.shift (off.eval args)).rebaseBox (idx.eval args) := by
  rw [RecordCode.placed_read]
  have data : List.ofFn (fun j : Fin (S.tags r).length => ((S.tags r)[j.val],args (pin j))) = marked a := by
    simp only [scalar]
    exact trueRow
  rw [Stored.fromTags_read (S.tags r) pin args a data]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end
