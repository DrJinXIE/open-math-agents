-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0008
import OAI.Fused.B0358
import OAI.Fused.W0004
import OAI.Fused.W0001b
import OAI.Fused.W0002
import OAI.Fused.B0311x13
import OAI.Computability.BorderVNP.DiagonalFactoryReplay
import OAI.Fused.B0300x5
import OAI.Fused.B0338
import OAI.Fused.B0256
import OAI.Fused.B0342x0
import OAI.Fused.B0345
import OAI.Fused.B0299x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalJointReaderValue
section
/-! # The actual matrix entry left on a globally accepted physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : PositiveTeam id gen n w)

/-- The unique returning deterministic subtotal computation on a passing
prepared assignment. Its output memory contains the serialized totals. -/
noncomputable def finish (p : S.Prefix) (ok : S.tallyReturns p) :
    Returns (finishExpansion signedOccurrences) S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 :=
  ok.some

/-- A returning nonlead tally has exactly the unit continuation weight. -/
theorem other_reader_one (p : S.Prefix) (ok : S.tallyReturns p)
    (other : (S.finish p ok).val.2.2 (S.pub 0).val ≠ 0) : S.readerWeight p = 1 :=
  Diagonal.tallyValue_otherTeam _ _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
    (S.finish p ok).property other

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Physical lead-team receipt on the native memory produced by its genuine
finished subtotal stage. Its fields name actual locations and bytes, not
an assertion that a contraction or a matrix has the desired value. -/
structure ReaderImage (pub : Arg → Word w) (out : Memory w)
    (rowBits colBits : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (μ : Fin (pairedTableParameters (k+1) s) →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ) where
  /-- Packed reader's public work registers and source addresses. -/
  base : ℕ
  /-- Start of the native residue entry's working region. -/
  entry : ℕ
  /-- Packed literal containing its actual gate program. -/
  dense : ℕ
  /-- Substituted binary index. -/
  row : ℕ
  /-- Live binary index. -/
  col : ℕ
  /-- Binary subtotal word array. -/
  totals : ℕ
  /-- The same extended directory stored in the native packet. -/
  extension : Fin 81 → Word w
  /-- Physical output of the finite-field staged reader is allocated in this word range. -/
  layout : DiagonalResidueRAM.Layout base entry dense
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates w
  /-- The startup frame fits the public address space. -/
  frame : (pub 0).val+30 < 2^w
  /-- Native read of the finite circuit header. -/
  control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query)
  /-- The bytes of the actual advised circuit remain at the addressed memory range. -/
  literal : DiagonalTallyBits.WordsAt out dense ((reader.nativePacket base entry row col totals extension).entry.map wordBits)
  /-- Every named original bit of the substituted row is present. -/
  rowImage : ∀ j, out (row+j.val) = wordBit w (rowBits j)
  /-- Every original bit of the independent live column is present. -/
  colImage : ∀ j, out (col+j.val) = wordBit w (colBits j)
  /-- The accumulated parameter exponents occupy their numbered coordinates. -/
  powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit w ((μ i).testBit j.val)
  /-- Every gadget coordinate is the true sum of its occurrence multiplicities. -/
  gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
    wordBit w ((δ i).testBit j.val)

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin (teamPred+1)) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)
    (a : PositiveAssignment S joint) (ok : positivePass S joint a)

/-- Reduction of this actual accepted joint term. All nonlead subtotal
continuations return one. The lead team's genuine circuit handles the
independently guessed raw pin, including out-of-range codes. -/
theorem joint_entry (rowBits : Fin ((h+2)*pin) → Bool) (j : Index (Fin (Module.finrank (ZMod R.p) chart.E))
    (Fin h) (chart.pinRadius (teamPred+1) r)) (t : Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp)
    (sign : (joint a.1).privateWeight a.2 = 1)
    (team : ∀ u, ((S u).finish (a.1 u) (ok.2 u)).val.2.2 ((S u).pub 0).val = u.val)
    (I : ReaderImage reader (S 0).pub ((S 0).finish (a.1 0) (ok.2 0)).val.2.2 rowBits
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l))
    (range : ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents))
    (widthP : ∀ i, t.exponents i < 2^tally)
    (multiplicity : ∀ l, ∑ u, t.counts u l < 2^multBits)
    (widthG : ∀ l, ∑ u, t.counts u l < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (positiveWeight S joint a : ZMod R.p) = (codec.decode rowBits).elim 0 fun i =>
      entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius (teamPred+1) r) (R.p^reader.power)
        (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) t.exponents i j
        (t.coefficient chart.gadgets) := by
  intro codec
  unfold positiveWeight
  rw [sign,one_mul,Finset.prod_eq_single (0 : Fin (teamPred+1))]
  · have read := reader.tallyValue_entry (S 0).pub _ _ _ signedOccurrences signedOccurrences_deterministic (by decide)
      ((S 0).finish (a.1 0) (ok.2 0)).property (Fin.ext (team 0)) I.base I.entry I.dense I.row I.col I.totals I.extension
      I.layout I.frame I.control I.literal rowBits (codec.encode j) t.exponents (fun l => ∑ u, t.counts u l)
      I.rowImage I.colImage I.powers I.gadgets range widthP multiplicity widthG
    have back : (boxPinCodec h reader.rankFits reader.boxFits).decode (codec.encode j) = some j :=
      (codec.decode_eq_some (codec.encode j) j).mpr rfl
    change _ = (codec.decode rowBits).elim 0 _ at read
    simp only [back,Option.elim_some] at read
    refine read.trans ?_
    unfold Tally.coefficient
    congr 1
  · intro u _ other
    exact (S u).other_reader_one (a.1 u) (ok.2 u) (fun eq => other (Fin.ext ((team u).symm.trans (congrArg Fin.val eq))))
  · simp

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfilePaidTags
section
/-! # The paid box reports the selected tagged entries, before evaluating their scalars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals PaidBox Diagonal.CellEntries
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    {Param Gadget : Type*} (e : PaidIdentity K D m) (src : Pack D P bits (Entry Param Gadget))
    (field : src.layout.Tables K) {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : src.layout.Edge → Bool) (first : Fin D × Bool)
    (q : ProfileCounts e (blocks src.layout bin perm m)) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (a : A) (i : Fin e.count) (v : (e.net i).Site)

local notation3 "p₀" => (⟨src.layout,field⟩ : Pack D P bits K)
local notation3 "G₀" => (output e p₀ bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p₀ bin perm positive first q a i v

/-- Every local assignment has exactly one successful staging word and reports exactly
the scalar positions occurring in its tagged product, including repeated positions. -/
theorem tag_read (edgeID : (G₀).Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (z : ∀ c : Incident G₀ here₀, Fin ((G₀).width c.val) → Bool)
    (x : ∀ u : Attached G₀ here₀, Fin (bits u.val) → Bool) :
    Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead (inputWords G₀ edgeID portID here₀ z x) (fun _ => True)
      ((roundTags src bin perm e pos positive first q).table here₀ z x) num) := by
  let wires := extendWires G₀ here₀ z
  let ext := extendPorts G₀ here₀ x
  have hz : (fun c : Incident G₀ here₀ => wires c.val) = z := by
    funext c k
    simp only [wires,extendWires,dite_eq_left c.property]
  have hx : (fun u : Attached G₀ here₀ => ext u.val) = x := by
    funext u k
    simp only [ext,extendPorts,dite_eq_left u.property]
  let selected (j : Fin ((q a).val i)) := pos (selectedEntry e i v (q a).val
    (PaidPhysical.profileWires e p₀ bin perm positive first q a wires) j)
  let words := inputWords G₀ edgeID portID here₀ z x
  let canon := canonicalWork ((q a).val i) (incoming G₀ here₀) e i v
    (starts e p₀ bin perm positive first q a i v edgeID portID) words
  let seen := List.ofFn fun j => (false,some (num (selected j)))
  let tagged : (G₀).Tables (Entry Param Gadget) := (roundTags src bin perm e pos positive first q).table
  have ht := PaidPhysical.tagged_read e src field bin perm positive first q pos a i v wires ext
  change tagged here₀ (fun c : Incident G₀ here₀ => wires c.val) (fun u : Attached G₀ here₀ => ext u.val) = ∏ j, gadget (Param := Param) (selected j) at ht
  rw [hz,hx] at ht
  change Nonempty ((physical e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos)).TagRead words
    (fun _ => True) (tagged here₀ z x) num)
  rw [ht]
  have pass : (∏ j, gadget (Param := Param) (selected j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => WithZero.coe_ne_zero
  refine ⟨⟨canon,seen,trivial,?_,fun _ => PaidPhysical.observed_count (Param := Param) selected num⟩⟩
  intro g os _
  have h := physical_work_iff e p₀ bin perm positive first q a i v edgeID portID (num ∘ pos) wires ext g os
  rw [hz,hx] at h
  exact h.trans ⟨fun h => ⟨pass,h⟩,And.right⟩

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords
section
/-!
# Record certificates on the actual publicly normalized site execution

The fixed source path contributes the record factor of each selected dense
physical stage. The machine contributes the concrete destination numbering
of each true histogram. Both per-tile assertions are evaluated on those
same physical states, with the original leaf records supplied independently
at each occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- Uniform per-tile record multiplier fixed before the layout, level, field entries or ordinal. -/
noncomputable def recordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => (S.source.pattern i).record*S.fanIn) S.finalCap

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

/-- The original input record maps on the actual site network passed to the subdivision. -/
def inputFields (fields : ∀ i, RecordData (input i).layout) (i : Fin (S.fanIn^S.rounds)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The real record maps installed on the ordinary flat network of this original histogram ordinal. -/
noncomputable def recordFields (fields : ∀ i, RecordData (input i).layout) (q : Mch.F.Hist run.flat) :
    RecordData (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout :=
  let r := Mch.F.siteRecords Mch.saveNames run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Transfer the stated original per-tile cap through the actual starting route equality. -/
theorem inputFields_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Uniform terminal bound on the installed public and expanded fields of the same flat
summands as the exact normalized tensor expansion. -/
theorem recordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (q : Mch.F.Hist run.flat) t, 1+localRecords (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout ex
      (run.recordFields fields q).prior (run.recordFields fields q).payload
      (fun v => reduceMove (d+1) ((run.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) := by
  intro q t
  exact Mch.F.siteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.out q) t

/-- The retained fields on the ordinary external-slot layout at the execution's own
enumerated public summand number. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout := run.recordFields fields (run.enum j)

/-- Both record modes obey the fixed multiplier on the same finite enumeration of the
ordinary site packs that appears in the execution's tensor identity. -/
theorem expansionRecords_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun j => run.recordCertificate fields ex M hm (run.enum j)

/-- The same cap throughout every original normalized physical subtree, counting the
actual records installed by its selected cuts and second row numberings. -/
theorem intermediateRecordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q)
      (Mch.F.replayRecords Mch.saveNames n hn (run.flat ∘ pick)
        (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q) ex
      (S.recordFactor*(1+M)) :=
  Mch.F.intermediateSiteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records S.finalCap
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) n hn pick q

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDenseSiteEpoch
section
/-! # Cross-field replay on the physical dense site epoch

The reference field determines every sorted cable slot, sample selector and minimizing
terminal motion. Independent input tags and a relation-preserving specialization of
the crossing entries are installed on those same layouts. The summation uses the
execution's own enumeration of dense histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private sameStorage from OAI.Fused.B0300x5
attribute [local instance] portFintype

variable {D m d exp : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
  [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Install independent scalar tags through the equality subdivision of the actual leaf. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact saved.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- The subdivision preserves the evaluated leaf polynomial, for every external assignment. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (saved.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The public stage sends each edge to the dense rank of its actual stored row number. -/
noncomputable def storage (M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits) : DenseReplay.Saved M.F :=
  fun i c q => by
    change Storage ((M.F.stage i c).result e q).pack.layout (M.F.advance i c q).val.pack.layout
    rw [M.stored i c q]
    exact Storage.dense _ (M.after i c (M.F.stage i c) q).number

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- Tagged specialized summand at the finite ordinal of the true stored and flattened
reference site layout, preserving the same row-major external ports and unary labels. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Evaluate the actual finite set of stored histories on independent tagged leaves
in the specialization field. No geometric choices are made over that field. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (S.fanIn^S.rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.publicFlat_sum M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) values (DenseReplay.move_exact M.F y hy pos (storage M) values lookup)
    S.rounds le_rfl run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- Use the original site coordinates on the independently valued leaf. -/
noncomputable def inputRoutes (i : Fin (S.fanIn^S.rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) (S.high d) S.budget :=
  (route i).withTables ((t i).valued values).table

/-- Use the reference minimizing motion and actual stored endpoint addresses on the
specialized output. Only the scalar tables have been installed from the specialization. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) (d+1) S.budget :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Width and spatial concentration are measured on the same true terminal routes. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := M.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ S.finalWidth*shadow.length ∧ r.incidenceConcentration ≤ S.finalConcentration*shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- The reference potential inequality applies without changing the density order,
calibrated saving, selected motion or the absolute epoch level. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (inputRoutes (route := route) t values i).potential S.weight)/2 +
        S.error*Fintype.card (Cube D → Deck (S.high d+1)) := run.expansion.bound j

/-- Both sparse and expanded input record fields obey the same calibrated bound on
the identical output enumeration and physical row order. -/
theorem records_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (cap : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((inputRoutes (route := route) t values i).origin v) = u) ≤ cap) :
    ∀ (j : Fin run.expansion.terms) u,
      1+localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove (d+1) ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        S.recordFactor*(1+cap) :=
  run.expansionRecords_bound fields ex cap hm

end Diagonal.CellEntries.DenseSiteReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDenseTerminal
section
/-! # Replay over all outer epochs of the sorted physical factory

The dense programs and their reference-field geometry are fixed before the scalar
specialization. Local expansions use the stored sorted cable order. The outer replay
then sums precisely the factory's public histories and the independent hidden
choices of all its bottom bundles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseTerminal

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round Cover
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type}
  [Field K] [Field E] [Fintype P] [Fintype Team] [Fintype Param]
  {bits : P → ℕ} {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  (program : Factory.Dense.Programs S)


variable {start T : ℕ} (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The particular dense site execution underlying this active factory node. -/
noncomputable abbrev execution {t : ℕ} (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t) :=
  program.run ((Factory.ofDenseSchedule program).depth start (t+1)-1) ((Factory.ofDenseSchedule program).levels deep ht).1
    (Port (Factory.ofDenseSchedule program).fan P t) (width bits (Factory.ofDenseSchedule program).fan t) (fun i => (child i).pack)
    (fun i => reindexRoutes ((Factory.ofDenseSchedule program).levels deep ht).2.2.symm (child i).route)

/-- Enumerate the team ports at epoch `n` by child indices and then by the original team. -/
noncomputable local instance {n : ℕ} : Fintype (Port (Factory.ofDenseSchedule program).fan Team n) := Replay.batchFinite (Factory.ofDenseSchedule program).fan Team n

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget)

/-- The tagged summands are taken from the original factory node's finite output
ordinal, using the chosen dense saved rows for every internal shortening step. -/
noncomputable def emit (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    FactoryReplay.Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) (Factory.ofDenseSchedule program) deep :=
  by
    intro t ht child tagged j
    letI : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
    exact DenseSiteReplay.term (execution program deep ht child) y hy pos tagged j

/-- Local arithmetic replay on the same finite output indices as the factory's
width and site concentration estimates. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (t : ℕ) (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (tagged : ∀ i, Tracked (Port (Factory.ofDenseSchedule program).fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits (Factory.ofDenseSchedule program).fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit program deep y hy pos t ht child tagged j).valued values).tensor x := by
  let : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
  exact DenseSiteReplay.sum_terms (execution program deep ht child) y hy pos tagged values lookup x

variable [Fintype Hidden] (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- Conditioned parameter polynomial and unary positions on the complete actual
outer history, with its specified independent bottom assignments. -/
noncomputable def terminal (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :
    Tracked (Port (Factory.ofDenseSchedule program).fan Team T) Param Gadget exp (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack.layout :=
  FactoryReplay.terminal (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) bottom base q z

/-- The product of the bottom polynomial sums is the full sum over the reference
factory's actual terminal histories and all independent bottom choices, interpreted
in the scalar field of this branch. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((Factory.ofDenseSchedule program).fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal program deep y hy pos bottom base q z).flat.valued values).tensor x :=
  FactoryReplay.terminal_sum (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) values
    (correct program deep y hy pos values lookup) bottom base x

end Diagonal.CellEntries.DenseTerminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewDenseFactory
section
/-! # Site ancestry on the actual dense site schedule and every outer branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Cover Epoch Epoch.Round CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Installation in the dense site machine keeps each original vertex
through the measured equality subdivision of that particular input pack. -/
noncomputable def denseInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans stored)

/-- The complete dense site epoch keeps the original flat tuple's host
addresses on each of its actual sorted and stored output networks. -/
noncomputable def denseEpochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (denseInstalledHosts run)).trans
    (normalizedHosts M.F (DenseSiteReplay.storage M) run.flat (run.enum j))

variable (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The chosen active outer profile is the finite output of the physical
dense machine on that tuple. -/
noncomputable def denseFactoryStepHosts : FactoryStepHosts (bits := bits) (Factory.ofDenseSchedule program) deep := by
  intro n hn child
  unfold Factory.epoch
  rw [dite_eq_left hn]
  let F := Factory.ofDenseSchedule program
  let actual := program.run _ (F.levels deep hn).1 _ _ (fun i => (child i).pack)
    (fun i => reindexRoutes (F.levels deep hn).2.2.symm (child i).route)
  exact denseEpochHosts actual

/-- The retained vertex map for every attained profile history of the
actual dense factory, on its true flattened terminal network. -/
noncomputable def denseOuterHosts (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin ((Factory.ofDenseSchedule program).fan^T) => bottom.pack)).layout
      (flattenPack T (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack).layout :=
  factoryOuterHosts (Factory.ofDenseSchedule program) deep (denseFactoryStepHosts program deep) bottom q

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
variable (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)

/-- The actual final cover tile at which this original bottom box is located. -/
noncomputable def denseOriginTile (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (v : bottom.pack.layout.Site) :=
  let F := Factory.ofDenseSchedule program
  let state := (F.histories deep bottom T).term q
  reduceMove (F.depth start T) (state.route.origin ((denseOuterHosts program deep bottom q).site ⟨i,v⟩))

/-- Delivery to the final host of an original grouped port uses the same
tile as delivery to its original private box. -/
theorem denseOriginTile_attach (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let F := Factory.ofDenseSchedule program
    let state := (F.histories deep bottom T).term q
    denseOriginTile program deep bottom q i (bottom.pack.layout.attach p) =
      reduceMove (F.depth start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := denseOuterHosts program deep bottom q
  let state := ((Factory.ofDenseSchedule program).histories deep bottom T).term q
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewDenseSum
section
/-! # The post-sew expansion on the very dense schedule used by the public allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule program).State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

section

/-- Unary slot owners after the complete public tree of dense epochs. -/
noncomputable local instance denseSewnOwnerFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule program).fan Team j) :=
  Replay.batchFinite (Factory.ofDenseSchedule program).fan Team j

/-- The exact tagged network with the dense allocator's real row order, the
physical paired cables and one remaining input word per team and initial site. -/
noncomputable def denseSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :=
  factorySewnTerm (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    hg q z

/-- The exact post-sew formula on the dense, input-sorted profile histories.
The grouped input and the delivered words are those of the physical
processor layout. The original port owners travel through the actual
subdivisions, input sorts, profile insertions and subsequent dense saves. -/
theorem sum_dense_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((Factory.ofDenseSchedule program).fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p =>
        factoryInputs (Factory.ofDenseSchedule program) G axes gridDepth count pin ext (i,p))) =
      ∑ q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index,
        ∑ z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden,
          ((denseSewnTerm program G axes gridDepth order position deep count bottom installed
            y hy pos base hg q z).valued values).tensor bank :=
  sum_factory_sewn (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    base values (DenseTerminal.terminal_sum program deep y hy pos bottom base values lookup)
    hg pin bank delivered

end
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSewnTape
section
/-! # The exact substituted parse row on the attained dense histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- The actual registered handoff/sorter wiring with the chosen program and site literals. -/
abbrev wiring (pins : ℕ) := tapeWiring p free
  (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := ec) (W := width)) pins link (k+1) fit

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance batchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Cast the actual zero-literal conditioned table to the public bottom
state selected by the site compiler. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The compressed physical network, sewn at its retained exterior hosts.
It depends only on the public history and the original port layout. -/
noncomputable def network (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index) :
    Network D (FreeBlock R (tileCount axes gridDepth)) (fun _ => inputBlockWidth r (k+1) axes gridDepth) :=
  let L := (flattenPack T (((Factory.ofDenseSchedule U).histories deep bottom T).term q).pack).layout
  let keep := (Retains.parallel (fun _ : Fin ((Factory.ofDenseSchedule U).fan^T) =>
    Retains.ofEq installed.symm)).trans (denseOuterHosts U deep bottom q)
  let h := blockHosts (wiring p fit free pins) axes gridDepth order position
    ((Factory.ofDenseSchedule U).fan^T) copies count L keep
  h.bundle.layout.packExternal (fun _ : FreeBlock R (tileCount axes gridDepth) =>
    inputBlockWidth r (k+1) axes gridDepth) h.groupOwner

/-- The precise tagged tables after all normalized epochs, carrying the
fine-route private choices and the matched physical exterior wires. -/
noncomputable def tags (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position) :
    Tracked (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network U p fit position free deep count bottom installed q) :=
  denseSewnTerm U (wiring p fit free pins) axes gridDepth order position deep count bottom installed y hy pos
    (base U p fit W position bottom installed) hg q z

/-- These fully compressed and sewn terms compute the original formal
substitution on the actual installed program literals and each actual pin.
The finite scalar specialization is applied only after the whole geometry
and original fine-route assignments have been fixed. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (wiring p fit free pins) pin z) :
    substituted E k s (wiring p fit free pins).slot pin = ∑ q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index,
      ∑ z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position,
        ((tags U p fit W position free deep count bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_bottom (Factory.ofDenseSchedule U) count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_dense_sewn U (wiring p fit free pins) axes gridDepth order position deep count
    bottom installed y hy pos (base U p fit W position bottom installed) values lookup hg pin bank delivered))
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedTape
section
/-! # Complete numbered parse-row expansion on the actual physical tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape


open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance numberedBatchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))


/-- Original exponent-word teams in the row-major order of the physical machine. -/
def teamNumber (fan T copies R : ℕ) (count : fan^T*copies = R+1) :
    Port fan (Fin copies × Unit) T ≃ Fin (R+1) :=
  (portEquiv fan (Fin copies × Unit) T).trans
    (((Equiv.refl (Fin (fan^T))).prodCongr (Equiv.prodUnique (Fin copies) Unit)).trans
      (teamBlocks (fan^T) copies count).symm)

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T)
      cn cd cb ch cK (network U p fit position free deep count bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The scalar and length declaration choices are attached to that same path. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned U p fit W position free deep count bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network U p fit position free deep count bottom installed) packet
    (tags U p fit W position free deep count bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (teamNumber _ T copies R count) (wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq U p fit W position free deep count bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomScalarCounts
section
/-! # No replacement scalar occurrences in the actual private bottom checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing
open scoped Classical

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Empty scalar multiplicities are preserved when the tagged tables are
installed through equality of their physical layouts. -/
theorem cast_no_gadgets (t : Tracked Team Param Gadget exp N) (eqn : N = M)
    (empty : ∀ v a x, (counters (t.tags v a x)).2 = 0) :
    ∀ v a x, (counters ((t.castLayout eqn).tags v a x)).2 = 0 := by
  cases eqn
  exact empty

variable {H A : Type} {N : Network D P (fun _ => 1)} (width : A → ℕ)
    (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Concatenating copies and grouping the external tile words introduces
only existing factors and keeps every scalar multiplicity at zero. -/
theorem grouped_no_gadgets {copies : ℕ} (z : Fin copies → H)
    (empty : ∀ j v a x, (counters ((base j).tags v a x)).2 = 0)
    (v a x) : (counters ((groupedCopies width lane owner aligned base z).tags v a x)).2 = 0 :=
  repeat_no_gadgets (fun i => (base (z i)).tags) (fun i => empty (z i)) v a _

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch.Prewire
open Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {D q depth R r t pins link inner n g copies : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The named grouped, routed seed checker contains precisely zero gadget
ID occurrences on every private assignment and every incident wire word. -/
theorem bundle_no_gadgets (z : Fin copies → W.Hidden position) (v a x) :
    (counters ((W.bundle (Gadget := Gadget) position copies z).tags v a x)).2 = 0 := by
  apply Tracked.grouped_no_gadgets
  intro j
  exact Tracked.cast_no_gadgets ⟨W.seedTags (Gadget := Gadget) position j,W.seedWords position j⟩
    (W.seedGrid_eq position) (W.seed_no_gadgets position j)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedReportUses
section
/-! # Numbering the original unary occurrences in a processor's assigned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Shortening.Adaptive DiagonalTallyCellReports
open BorderVNP.Cube.Physical
open scoped Classical

/-- Row-major original leaf and copy labels name precisely one of the
recursive mathematical slots for each grammar parameter and exponent bit. -/
def originalReportSlots {Param : Type} (fan depth copies B : ℕ) :
    Fin copies × (Fin (fan^depth) × (Param × Fin B)) ≃ PowerSlot (Port fan (Fin copies × Unit) depth) Param B where
  toFun z := ((portEquiv fan (Fin copies × Unit) depth).symm (z.2.1,z.1,()),z.2.2)
  invFun i := let old := portEquiv fan (Fin copies × Unit) depth i.1; (old.2.1,old.1,i.2)
  left_inv z := by simp
  right_inv i := by
    rcases i with ⟨t,w⟩
    let index := portEquiv fan (Fin copies × Unit) depth
    change (index.symm ((index t).1,(index t).2.1,()),w) = (t,w)
    have eta : ((index t).1,(index t).2.1,()) = index t := by
      rcases index t with ⟨j,i,⟨⟩⟩
      rfl
    rw [eta,index.symm_apply_apply]

/-- Restrict an enumeration by the current owner while retaining the
independent original copy index. The target owner is checked on every slot. -/
def numberedOwnedSlots {C U V Team : Type*} (slots : C × U ≃ V) (owner : U → Team)
    (current : Team) (readOwner : V → Team) (same : ∀ c u, readOwner (slots (c,u)) = owner u) :
    C × {u // owner u=current} ≃ {i // readOwner i=current} where
  toFun a := ⟨slots (a.1,a.2.val),(same a.1 a.2.val).trans a.2.property⟩
  invFun i := let p := slots.symm i.val; (p.1,⟨p.2,(same p.1 p.2).symm.trans
    ((congrArg readOwner (slots.apply_symm_apply i.val)).trans i.property)⟩)
  left_inv a := by apply Prod.ext <;> simp
  right_inv i := Subtype.ext (slots.apply_symm_apply i.val)

variable {fan T copies R B H U : ℕ} {Param Gadget : Type} [Fintype Param]
    (count : fan^T*copies=R+1) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

local notation "batch" => SewnTape.teamNumber fan T copies R count
local notation "source" => originalReportSlots (Param := Param) fan T copies B
local notation "nums" => numberSlot (b := B) batch param

/-- The actual three-axis numerical encoding used by the residue reader. -/
def numberedOriginalReportSlots :
    Fin copies × (Fin (fan^T) × (Param × Fin B)) ≃ PowerSlot (Fin (R+1)) (Fin H) B :=
  (source).trans nums

/-- Finite enumeration of the native row-major nested batch labels. -/
noncomputable local instance numberedInputTeams {f n c : ℕ} : Fintype (Port f (Fin c × Unit) n) :=
  Replay.batchFinite f (Fin c × Unit) n

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
  (words : PowerWords (Port fan (Fin copies × Unit) T) Param Gadget B N tags)
  (z : PowerSites.LocalEdges N) (x : PowerSites.LocalPorts N)
  {l : ReportLayout} (reports : List (ReportCell l))
  (owner : (Fin (fan^T) × (Param × Fin B)) → Fin (R+1)) (current : Fin (R+1))
  (readOwner : PowerSlot (Fin (R+1)) (Fin H) B → Fin (R+1))
  (sourceRows : UseOccurrence reports ≃ Fin copies × {u // owner u=current})
  (same : ∀ c u, readOwner (numberedOriginalReportSlots count param (c,u)) = owner u)

local notation "encoded" => numberedOriginalReportSlots (B := B) count param
local notation "numbered" => words.number batch param scalar

/-- Chronological physical uses, with their processing-team filter, in the
same slot coordinates as the genuinely numbered power tally. -/
noncomputable def numberedReportSource :
    UseOccurrence reports ≃ {i // readOwner i = current} :=
  sourceRows.trans (numberedOwnedSlots encoded owner current readOwner same)

/-- The integer descriptor of each true native use has the numbered grammar
coordinate and exactly the weight of its own physical path bit. -/
theorem numberedReportSource_pair
    (agree : ∀ u : UseOccurrence reports, let a := sourceRows u
      let s := source (a.1,a.2.val)
      occurrencePair reports u = ((param a.2.val.2.1).val,if words.localUse z x s.1 s.2.1 s.2.2 then 2^s.2.2.val else 0))
    (u : UseOccurrence reports) :
    let i := (numberedReportSource count param reports owner current readOwner sourceRows same u).val
    occurrencePair reports u = (i.2.1.val,if (numbered).localUse z x i.1 i.2.1 i.2.2 then 2^i.2.2.val else 0) := by
  let a := sourceRows u
  let w := source (a.1,a.2.val)
  change occurrencePair reports u = ((param w.2.1).val,if (numbered).localUse z x (batch w.1) (param w.2.1) w.2.2 then 2^w.2.2.val else 0)
  rw [PowerWords.number_localUse,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact agree u

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
