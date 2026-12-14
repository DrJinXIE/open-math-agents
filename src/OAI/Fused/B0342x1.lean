-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0342x0
import OAI.Fused.B0332
import OAI.Fused.B0325
import OAI.Fused.B0326

-- SOURCE OAI.Computability.BorderVNP.PackedGridSourceInventory
section
/-! # Exact inventory and distinct native tags of the prewired bottom grid

The actual routed original vertex is retained for each parameter and exponent
position. Copies of a bottom bundle consume one bit for each such original
position; subdivision and grouping do not create additional uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open private keyProperties labelKey from OAI.Fused.B0342x0
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
local notation "V" => Fin q → Deck (depth+2)
local notation "rules₀" => W.routedRules position (sidecarReport code)
/-- True original one-copy factors at this routed cell, with the published
parameter and bit-position source names. -/
noncomputable abbrev nativeFactors (c : V) :=
  factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => (rules₀) v.val)
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID

/-- Both immutable scalar labels are retained by the three-field native source tag. -/
theorem sidecarReport_injective : Function.Injective (sidecarReport code (r := r) (d := d)) := by
  intro j k h
  exact Prod.ext (code.injective (congrArg Port.base h)) (Fin.ext (congrArg Port.copyStride h))

/-- One-copy source tags in the original factor order are distinct as typed
ports, before conversion to the private three-field positions. -/
theorem sidecar_tags_nodup (c : V) (next : ℕ) :
    ((sidecar next (rows₀ c)).map Prod.fst).Nodup := by
  apply List.Nodup.of_map (fun p : Port => (p.base,p.copyStride))
  have h := (keyProperties W position code siteID edgeID portID c next).1
  simpa only [sidecarPositions,positions,List.map_map,Function.comp_def,labelKey] using h

set_option maxHeartbeats 1000000 in
/-- The complete native tag at a physical row decodes to the real owned
parameter and exponent index; its remaining field is the fixed zero. -/
theorem sidecar_tag_at (c : V) (next : ℕ) (i : Fin (sidecar next (rows₀ c)).length) :
    ((sidecar next (rows₀ c)).get i).1 = sidecarReport code
      (W.sidecarEquiv position code siteID edgeID portID c next ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩).val := by
  let pos : Fin (W.sidecarPositions position code siteID edgeID portID c next).length :=
    ⟨i.val,by simpa [sidecarPositions,positions] using i.isLt⟩
  let j := W.sidecarEquiv position code siteID edgeID portID c next pos
  let tag := ((sidecar next (rows₀ c)).get i).1
  have hm : tag ∈ (sidecar next (rows₀ c)).map Prod.fst := List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
  rw [sidecar_tags] at hm
  obtain ⟨f,hf,htag⟩ := List.mem_filterMap.mp hm
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
  rw [factorTag_rule] at htag
  obtain ⟨k,_,hk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u.val tag).mp htag
  have prop := W.sidecarEquiv_fields position code siteID edgeID portID c next pos
  have hfield : tag.base = code j.val.1 ∧ tag.copyStride = j.val.2.val := by
    simpa only [tag,j,sidecarPositions,positions,pos,List.get_eq_getElem,List.getElem_map] using
      And.intro prop.1 prop.2.1
  have hj : k = j.val := Prod.ext (code.injective ((congrArg Port.base hk).trans hfield.1))
    (Fin.ext ((congrArg Port.copyStride hk).trans hfield.2))
  exact hk.symm.trans (congrArg (sidecarReport code) hj)

/-- The exact one-copy use count over all cells is the number of parameter and
exponent pairs in the prewired query. -/
theorem sidecar_total_count :
    (∑ c : V, count (rows₀ c)) = Fintype.card (WeightSites n g r d) := by
  let w : WeightSites n g r d ↪ (W.routedFine position).Site :=
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).trans Function.Embedding.inl
  apply total_grid_count (W.routedFine position) (cell position W.route) siteID edgeID portID
    (rules₀) w
  intro v
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨tag,ht⟩
    obtain ⟨j,hj,_⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v tag).mp ht
    exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨_,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hj,rfl⟩⟩

/-- Across any number of bottom bundles with the prescribed copy count, the
native weighted-use entries are exactly one per parameter, bit place and copy. -/
theorem sidecar_total_copies (bundles copies : ℕ) (next : Fin bundles → V → ℕ) :
    (∑ z : Fin bundles, ∑ c : V,
      (W.sidecarPositions position code siteID edgeID portID c (next z c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  change (∑ z : Fin bundles, ∑ c : V, (positions (next z c) (rows₀ c)).length*copies) = _
  simp only [positions_length,← Finset.sum_mul]
  rw [W.sidecar_total_count position code siteID edgeID portID]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

/-- Independent private placement choices in distinct bottom bundles have the
same exact source count. The native rows may have different names and orders. -/
theorem sidecar_total_witnesses (bundles copies : ℕ) (wits : Fin bundles → WiredWitness G d D q depth order state)
    (sites : ∀ b, ((wits b).routedFine position).Site ↪ Fin s)
    (edges : ∀ b, ((wits b).routedFine position).Edge ↪ Fin m) (next : Fin bundles → V → ℕ) :
    (∑ b : Fin bundles, ∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      bundles*Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)*Nat.clog 2 (r*(2*d.val+1)+1)*copies := by
  have hb (b : Fin bundles) : (∑ c : V,
      ((wits b).sidecarPositions position code (sites b) (edges b) portID c (next b c)).length*copies) =
      Fintype.card (WeightSites n g r d)*copies := by
    change (∑ c : V, (positions (next b c) ((wits b).nativeFactors position code (sites b) (edges b) portID c)).length*copies) = _
    simp only [positions_length,← Finset.sum_mul]
    rw [(wits b).sidecar_total_count position code (sites b) (edges b) portID]
  simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
    WeightSites,Fintype.card_prod,Nat.mul_assoc]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredWitnessTape
section
/-! # A named routed witness chosen before the private tape literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r pins link k a regs w e width : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(cutWidth (k+1)+a))+R*link+
      Wires.innerWidth r regs w e width ≤ k+1)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The shared zero-literal layout on the actual tape sorter and register-frame wires. -/
abbrev tapeTemplate (pins : ℕ) :=
  tapeWiring p (fun _ _ (_ : Fin a) => false)
    (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit

/-- The real degree-component table and its designated root slot on the
fixed zero-tail tape wiring. A witness can be selected before any literal installation. -/
theorem exists_tapeWitness (s : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    Nonempty (WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s)) := by
  have hr₀ : 0 < r := (Nat.pow_pos (by omega : 0 < (k+1)+s+2)).trans_le hr
  exact exists_wiredWitness _ _ _ _ _ _ _ s rfl (by simp [Nat.mul_comm]) hr
    (tape_edges_le r regs w e width hr₀)

namespace WiredWitness

variable {s : ℕ} {order}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- After the private literal tail is installed, the *original named* zero-template
witness has the desired physical team contraction. Its site names, private routes,
hidden assignments and tagged local table functions are retained. -/
theorem tape_seed_value {Gadget : Type} {E : Type*} [CommRing E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (team : Fin (R+1))
    (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width)) pins link (k+1) fit
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v b x => interpret values (W.seedTags position z v b x)) (fun j _ => publicBits G team pin ext j)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Wires.Edge r regs w e width → Bool,
      ∏ j, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (G.word pin ext int team j)) := by
  intro G
  refine (W.seed_value position values (publicBits G team pin ext)).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine (wired_queries_actual G (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) team pin ext).trans ?_
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChosenPacket
section
/-! # Deploying the chosen curve's reader and distinguished index in the actual literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM TeamContraction.ProcessorSlots Filter
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- The concrete row pin, live pin and subtotal address operands of the chosen board.
The literal contains the actual board program and the padding-safe binary encoding
of the distinguished index on the same curve and finite ground field. -/
noncomputable def ChosenReader.nativePacket (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) : ReferencePacket W ((h+2)*pin) :=
  ReferencePacket.ofCircuit base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)

/-- The full advised reference index in the literal is independent of the live pin. -/
theorem ChosenReader.nativePacket_reference (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).reference =
      (boxPinCodec h reader.rankFits reader.boxFits).encode reader.star := rfl

/-- The scalar entry region is exactly the payload required by the chosen reader's
physical execution theorem, at the actual row, column and tally source addresses. -/
theorem ChosenReader.nativePacket_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    (reader.nativePacket base entry row col totals extension).entry =
      payload W base entry (typedCircuit query (guess reader) reader.circuit)
        (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) := rfl

private theorem circuitBudget {g pubbits v : ℕ} (x : ReaderSizes) (hpub : pubbits = x.publicBits)
    (teams base entry : ℕ) (c : BooleanTranscript.Circuit (Fin pubbits ⊕ Fin v) g)
    (src : Fin pubbits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length+jointBudget p.bits.length x.word+x.stagedCharge g+subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  subst pubbits
  exact ReferencePacket.staged_budget teams x base entry c src extension star

/-- The charge covers precisely the selected program, complete reference packet,
native startup, and the augmented common-prefix claim bits. -/
theorem ChosenReader.nativePacket_budget (reader : ChosenReader chart teams r multBits tally W pin)
    (base entry row col totals : ℕ) (extension : Fin 81 → Word W) :
    let p := reader.nativePacket base entry row col totals extension
    p.bits.length+jointBudget p.bits.length W+reader.charge+1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally) ≤
      10000*(teams+1)*(reader.charge+1)^2 := by
  let pow := R.p^reader.power
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),
    multBits,pin,tally,Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,pow,
    chart.pinRadius teams r,(pow-1)*chart.degreeSum,reader.gridCard⟩
  have hpub : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have ht := circuitBudget x hpub teams base entry (typedCircuit query (guess reader) reader.circuit)
    (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) extension
    ((boxPinCodec h reader.rankFits reader.boxFits).encode reader.star)
  intro p
  change p.bits.length+jointBudget p.bits.length W+reader.charge+
    (1+teams*((h+Fintype.card (G.Entry ⊕ ι))*tally)) ≤ 10000*(teams+1)*(reader.charge+1)^2 at ht
  omega

/-- The exact uniform quantifier order of the stretch schedule: for each fixed
polynomial chart bound and stage constants there is one threshold before the choice
of chart, field, selected reader, scalar operands, or extension values. -/
theorem StretchSchedule.eventually_nativePackets (S : StretchSchedule) (f : ℕ → ℕ)
    (hf : PolynomiallyBounded f) (A C factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let batch := stretch S.ρ n
      let T := f (adviceScale S.σ S.ρ n)
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (S.teamsPred n+1) batch (S.multBits n) (S.tally n) (S.word n) (T+6)),
        reader.charge ≤ A*(T+1)^C → ∀ (base entry row col totals : ℕ) (extension : Fin 81 → Word (S.word n)),
        let packet := reader.nativePacket base entry row col totals extension
        factor*(packet.bits.length+jointBudget packet.bits.length (S.word n)+reader.charge+1+
          (S.teamsPred n+1)*((pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*(S.tally n))) < batch := by
  obtain ⟨a,b,teamsFit⟩ := S.resources
  let H (M : ℕ) := a*(M+1)^b
  let J (M : ℕ) := A*(f M+1)^C
  let cost (M : ℕ) := factor*(10000*(H M+1)*(J M+1)^2)
  have hh : PolynomiallyBounded H := (PolynomiallyBounded.const a).mul ((PolynomiallyBounded.id.add (.const 1)).pow b)
  have hj : PolynomiallyBounded J := (PolynomiallyBounded.const A).mul ((hf.add (.const 1)).pow C)
  have hcost : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (hh.add (.const 1))).mul ((hj.add (.const 1)).pow 2))
  obtain ⟨L,e,glob⟩ := hcost.exists_global_bound
  filter_upwards [teamsFit,advice_polynomial_lt_batch S.positive S.separated (L*2^e) e,eventually_ge_atTop 1] with n teamBound room hn
  intro batch T k s ord R chart _ _ reader charge base entry row col totals extension packet
  let M := adviceScale S.σ S.ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have hTeam : S.teamsPred n+1 ≤ H M := by dsimp only [H,M]; omega
  have hCharge : reader.charge ≤ J M := charge
  have bound := reader.nativePacket_budget base entry row col totals extension
  calc
    _ ≤ factor*(10000*(S.teamsPred n+1+1)*(reader.charge+1)^2) := Nat.mul_le_mul_left _ bound
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ L*(M+1)^e := glob M
    _ ≤ L*(2*M)^e := by gcongr; omega
    _ = (L*2^e)*M^e := by rw [mul_pow,Nat.mul_assoc]
    _ < _ := room

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChosenStartup
section
/-! # The chosen finite-branch reader in the real signed site and its RAM startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins

/-- All local addresses of a chosen reader installation. The row and column addresses
are the actual substituted and live pin arrays; totals is the real summed exponent bank. -/
structure ReaderPlacement (w : ℕ) where
  /-- Beginning of the shared gate valuation bank. -/
  valuation : ℕ
  /-- Destination of the decoded entry program. -/
  entry : ℕ
  /-- Substituted row index. -/
  row : ℕ
  /-- Copy of the actual column index. -/
  column : ℕ
  /-- Summed exponent and multiplicity bank. -/
  totals : ℕ
  /-- Ordinary and extended scalar frame base. -/
  frame : ℕ
  /-- Contiguous residue-entry, extended-frame and H* bit packet. -/
  dense : ℕ
  /-- Destination of the common broadcast read from the actual exterior blocks. -/
  broadcast : ℕ
  /-- Exact 81 runtime extended-frame fields. -/
  extension : Fin 81 → Word w

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "indexWidth" => (pairedTableParameters (k+1) s + 2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (places : Fin (teams+1) → ReaderPlacement W)
variable (fit : Fits P lib r W a teams link n e)

/-- The native packet, with source addresses taken from this particular physical team's
three pin/subtotal arrays and its reference taken from the chosen reader on the curve. -/
noncomputable def ChosenReader.packetAt (loc : ReaderPlacement W) : ReferencePacket W indexWidth :=
  reader.nativePacket loc.valuation loc.entry loc.row loc.column loc.totals loc.extension

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperands (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiring P lib S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffset P lib r W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperands P lib S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSites (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

local notation "sites" => reader.startupSites P lib S places fit D boot geom bootBits geomBits strings
local notation "distinguished" =>
  PinCodec.encode (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits) reader.star

set_option maxRecDepth 3500 in
/-- Every real processor decodes the chosen team-specific bank from its actual signed
input word. The finite scalar bank discharges the public-frame premise at the same time. -/
theorem ChosenReader.site_operand_run (header : ℕ) (u : Fin (teams+1)) (j : Fin r)
    (pin : Fin indexWidth → Bool) (ext : Exterior teams r link → Bool)
    (int : Wires.Edge r reg W e (W+1) → Bool) (hw : 0 < W) (hH : 2^e ≤ n) :
    let B := operands header
    let G := wiring P lib (sites header) indexWidth link n e fit
    let F := G.processorFields u pin ext (B u).layout.ibase (B u).layout.hbase (B u).layout.starbase
    let stride := entryStride (TeamSite.Processor.machine P lib) (W+1) n (prefixCapacity r 32 reg W n+1+a) teams link
    (B u).Fits W → 2*(j.val*stride+(F.row j).length) ≤ 2^(W+1) → 2*(F.row j).length ≤ 4*(2^e) →
      ∃ ticks bank, ticks ≤ TeamSite.Processor.preludeTime (entryBudget W n e (F.row j).length)
          reg 32 W (last j) ∧
        StackRuns (TeamSite.Processor.code P lib) ticks TeamSite.Processor.start
          (StackCompiler.labeledInput TeamSite.Layout.input (List.ofFn (G.word pin ext int u j)))
          (TeamSite.Processor.beginBlock (last j)) bank ∧
        (∀ i : Arg, bank (TeamSite.Layout.site (.clock (.isa (.pub i)))) = wordBits ((B u).bank (S.publicWords u) i)) ∧
        PacketFrame (B u).layout (B u).broadcast (B u).advice (B u).entryWords W
          (fun _ => 0) (operand ((sites header).publicWords u)) := by
  intro B G F stride room address count
  let T := S.joint D start packs boot geom bootBits geomBits strings
  exact site_operands_loaded P lib T B packs link n e fit hw hH u j pin ext int
    (B u).layout.ibase (B u).layout.hbase (B u).layout.starbase room address count

set_option maxRecDepth 3500 in
/-- From the literal-initialized RAM on *every* team and every exterior assignment,
the native startup installs the chosen board's entry program, curve reference and extended
frame. The two jointly pinned stripes and original private input slots are still present. -/
theorem ChosenReader.joint_startup (header : ℕ) (u : Fin (teams+1)) (pin : Fin indexWidth → Bool)
    (ext : Exterior teams r link → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) :
    let T := sites header
    let B := operands header u
    let p := reader.packetAt (places u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let L := B.layout
    let F := G.processorFields u pin ext L.ibase L.hbase L.starbase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    B.Fits W → B.broadcast.Fits W B.frameBase → B.advice.Fits B.broadcast W B.frameBase →
    ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length →
    ∃ es z mz, Runs pub mac Evaluator.unitStartup bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mz ∧ PacketFrame L B.broadcast B.advice p.entry.length W (readings pub) (readings mz) ∧
      (∀ i : Fin 81, mz (B.frameBase+31+i.val) = (places u).extension i) ∧
      DiagonalTallyBits.WordsAt mz B.advice.dst (p.entry.map wordBits) ∧
      (∀ i : Fin indexWidth, mz (L.starbase+i.val) = TeamTapeInputEmit.word W (distinguished i).toNat) ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T B p pub G L F initial bounds space adviceRoom frameRoom
  have scalar := B.packetFrame (S.publicWords u) bounds
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds
  obtain ⟨es,z,mz,run,cost,events,input,installed,extension,entry,ref⟩ :=
    jointPacket_run P lib T packs link n e fit u pin ext L.ibase L.hbase L.starbase pub mac bank B.broadcast B.advice
      scalar (base.symm ▸ space) (base.symm ▸ adviceRoom) (base.symm ▸ frameRoom) rfl le_rfl rfl
  exact ⟨es,z,mz,run,cost,events,input,installed,base ▸ extension,entry,ref,
    signed_joint_image P lib (S.withOperands (operands header)) D packs boot geom bootBits geomBits strings fit
      u pin ext L.ibase L.hbase L.starbase regions⟩

set_option maxRecDepth 3500 in
/-- On the canonical exterior assignment the same jointly wired chosen-reader site also
executes the full native broadcast. Its copied header, original private strings, H* and
entry data all inhabit one final physical memory. -/
theorem ChosenReader.joint_header_startup (L : Routing.WireLayout (teams+1) r link) (bits : List Bool)
    (length : bits.length = L.header) (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool)
    (u : Fin (teams+1)) (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) :
    let T := sites L.header
    let B := operands L.header u
    let p := reader.packetAt (places u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    B.Fits W → f.Fits W B.frameBase → B.advice.Fits f W B.frameBase →
    ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length →
    B.frameBase+112 ≤ B.broadcastBase →
    (B.advice.dst+p.bits.length ≤ B.broadcastBase ∨ B.broadcastBase+L.header ≤ B.advice.dst) →
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T B p pub G ext F f initial bounds space adviceRoom frameRoom above apart
  have scalar := B.packetFrame (S.publicWords u) bounds
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds
  obtain ⟨es,z,mz,run,cost,events,post⟩ := JointHeader.packet_header_run P lib T packs link n e fit
    u pin L bits length payload B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase
    pub mac bank B.advice scalar (base.symm ▸ space) (base.symm ▸ adviceRoom) (base.symm ▸ frameRoom)
    rfl le_rfl rfl (base.symm ▸ above) apart
  exact ⟨es,z,mz,run,cost,events,post,
    signed_joint_image P lib (S.withOperands (operands L.header)) D packs boot geom bootBits geomBits strings fit
      u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
