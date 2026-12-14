-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.ShortenPublicRelativeBatch
import OAI.Fused.B0244
import OAI.Fused.B0214
import OAI.Fused.B0192x2
import OAI.Fused.B0313
import OAI.Fused.B0314a
import OAI.Computability.BorderVNP.TeamContractionLayout
import OAI.Fused.B0106x0
import OAI.Fused.B0256
import OAI.Fused.B0223
import OAI.Fused.B0317
import OAI.Fused.B0102x1
import OAI.Fused.B0226x1
import OAI.Fused.B0131x3

-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativePlacement
section
/-!
# Exact site descriptors of every physical shortening profile

The packed input stores each copy motion and translation once, each retained
site's old catalog and tile at its existing row, and each seed's bin and tile
at its own address. The output at the existing static site number is proved
equal to the tile and catalog of the sewn placement for every public histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing CombiningStep Cover Cover.AddressCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} [NeZero D] {K : Type*} [Field K]

private noncomputable def atNamedRow {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (r : Fin n) (j : Y) : Bool :=
  if h : ∃ x, name x = r then value h.choose j else false

private theorem atNamedRow_eval {X Y : Type*} {n : ℕ} (name : X ↪ Fin n)
    (value : X → Y → Bool) (x : X) (j : Y) : atNamedRow name value (name x) j = value x j := by
  have h : ∃ u, name u = name x := ⟨x,rfl⟩
  simp only [atNamedRow,dite_eq_left h,name.injective h.choose_spec]

variable {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] (N : Pack D P bits K)
variable (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- Packing the genuine geometric fields uses each actual row's stable name.
Unused input site and seed rows are zero-filled, including empty catalogs. -/
noncomputable def placementInput (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) : BatchPorts q p S d copies sites seeds → Bool :=
  Sum.elim (fun j => Sum.elim (fun n => decide (n=pick j.1))
    (productWires _ fun i => (shift j.1 (enum i) : Deck _)) j.2)
    (Sum.elim (fun j => atNamedRow old (fun v => Sum.elim
      (fun t => decide (t=(⟨normalize (a.oldLift v),a.oldType v⟩ : ↥S)))
      (tileWord enum _ (a.oldLift v))) j.1 j.2)
      (fun j => atNamedRow seed (fun s => Sum.elim (fun k => decide (k=a.code s))
        (productWires _ fun i => (a.deck s (enum i) : Deck _))) j.1 j.2))

/-- Wire encoding of the actual quotient site, with the output depth named
separately so that the positive quotient index can be written as a successor. -/
noncomputable def quotientRow (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : SurfaceHost I (lev+1)) : ProductSlots q l ⊕ ↥S → Bool :=
  Sum.elim (productWires l (fun i => hl ▸ productAddress lev x (enum i)))
    (fun t => decide (t.val=relative lev x))

private theorem quotientRow_projection (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l : ℕ}
    (lev : ℕ) (hl : lev+1=l) (x : HyperbolicHost I) :
    quotientRow enum S lev hl (productProjection (lev+1) x) =
      Sum.elim (tileWord enum l x) (fun t => decide (t.val=normalize x)) := by
  subst l
  rfl

/-- The occupied old and seed rows of a physical placement. This contract
allows arbitrary bits at unused padded site names. -/
structure PlacementReads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    {d copies sites seeds lev : ℕ} (home : Fin sites → Fin copies)
    (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (oldSite : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool) : Prop where
  /-- The site's own row and the shared choice bank of its copy. -/
  old : ∀ v, z ∘ oldPin q p S d home (oldSite v) = Sum.elim (fun n => decide (n=a.copyMotion v))
    (siteInput enum S _ _ (a.oldDeck v) (a.oldLift v) (a.oldType v))
  /-- The relative seed bin and the shared seed tile. -/
  bank : ∀ s i, z (.inr (.inr (seed s,i))) = Sum.elim (fun k => decide (k=a.code s))
    (productWires _ fun j => (a.deck s (enum j) : Deck _)) i

omit [Field K] [Fintype A] in
/-- The canonical zero-padded source is one realization of the occupied-row contract. -/
theorem placementInput_reads (enum : Fin q ≃ I) (p : Pattern I D) (S : Finset (HyperbolicHost I))
    (d lev : ℕ) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) {copies sites seeds : ℕ}
    (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds) (pick : Fin copies → Fin p.moves)
    (shift : Fin copies → I → gamma 1) (home : Fin sites → Fin copies)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v) :
    PlacementReads N bin perm enum p S home g a old seed
      (placementInput N bin perm enum p S d lev g a old seed pick shift) := by
  constructor
  · intro v
    funext j
    rcases j with j | j | j | j <;>
      simp only [placementInput,oldPin,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
        siteInput,rowInput,tileWord,hp,hs,atNamedRow_eval]
  · intro s i
    simp [placementInput,atNamedRow_eval]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows_of_reads (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (z : BatchPorts q p S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum p S home g a old seed z)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval z
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  rcases v with v | ⟨s,v⟩
  · change N.layout.Site at v
    change f.eval z (siteOrdinal e sites seeds (.inl (old v)),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.old v) j
    rw [batch.old z _ _ _ _ _ (reads.old v) j,a.moved v,quotientRow_projection]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,movedIndex,moved]
  · change BankSite e at v
    change f.eval z (siteOrdinal e sites seeds (.inr (seed s,(v : BankSite e))),j) =
      quotientRow enum (p.nextSites e S) lev hl (g.project s ((g.chart s).atSite
        ((e.profile (SeedIntervals.blocks N.layout bin perm m s) (counts s).val).position v))) j
    rw [batch.bank z (seed s) v (a.code s) (a.deck s) (reads.bank s) j,a.projects,quotientRow_projection,a.chartEq,
      profile_position e _ _ v]
    rcases j with j | j
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff,bankIndex,bankPoint,normalize_translate]

set_option maxHeartbeats 1400000 in
/-- Every selected histogram has the same site-row circuit. Its answer at
each stable physical site number is the tile and relative position of that
specific retained site, terminal or bank site in the actual sewn placement. -/
theorem BatchRows.placement_rows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) {d copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    {f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))} (batch : BatchRows enum p e S d home f)
    (lev : ℕ) (hl : lev+1=d+2*p.depth) (g : Placement (m := m) N bin perm I (SurfaceHost I (lev+1)))
    (a : PublicPlacement p S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ↪ Fin seeds)
    (pick : Fin copies → Fin p.moves) (shift : Fin copies → I → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (counts : Counts e N bin perm)
    (v : (physical N bin perm e positive counts).Site) (j : ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)) :
    f.eval (placementInput N bin perm enum p S d lev g a old seed pick shift)
      (StaticRows.siteRows e N old seed v,j) =
      quotientRow enum (p.nextSites e S) lev hl (g.postSites N bin perm e positive counts v) j := by
  apply batch.placement_rows_of_reads N bin perm enum p e S home lev hl g a old seed _
  exact placementInput_reads N bin perm enum p S d lev g a old seed pick shift home hp hs


end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStagedChart
section
/-! # The same residue pin and native reader at a selected signed branch

The word program, Frobenius power and distinguished index precede the later
layout and its private term expansion. The scalar entries of the weighted
reader are exactly the chosen common shortening and cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

/-- The scalar read at a fixed shortening or cube table position in the chart field. -/
noncomputable def AdvisedBranch.gadgets (chart : AdvisedBranch R) : G.Entry ⊕ ι → chart.E :=
  algebraMap R.E₀ chart.E ∘ R.entry

variable {Pin Wire : Type} [Fintype Wire]

/-- For this distinguished index, the paper's unit-plus-column rule fails on
some live input of every exact path expansion of the substituted network. -/
def ColumnFailure {E : Type} [Field E] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (B : Module.Basis (Fin d) (ZMod p) E) (H Q : ℕ) (hQ : 0 < Q)
    (teams r k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) → MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H) : Prop :=
  let h := pairedTableParameters (k+1) s
  ∀ (layout : Fin teams × Fin r → Fin (k+1) → InputSlot Pin Wire)
    (encode : Index (Fin d) (Fin h) H → Pin → Bool) (Path : Index (Fin d) (Fin h) H → Type)
    [∀ i, Fintype (Path i)] (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
    (∀ i, numberedSubstituted E k s ord layout (encode i) =
      ∑ j, monomial (μ i j) (a i j)) →
    ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
      (if j = star then 1 else 0) + ∑ i, ∑ l, entryWeight p B H Q hQ g (μ i l) i j (a i l)

/-- A small border circuit supplies the branch separately via `common_reader_inputs`.
Every such branch with the proved numerical ceilings supplies a charged physical
reader at the very pin and power that rule out the live column identity. -/
theorem staged_chart_data (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (Pin Wire : Type) [Fintype Wire] {q k s : ℕ}
      {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
      (chart : AdvisedBranch R) (teams r multBits tally word T : ℕ),
      ReaderInputs chart teams r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI := Fintype.ofFinite chart.E
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      let h := pairedTableParameters (k+1) s
      let L := batchDegree teams h r k
      let H := radius L chart.degreeSum
      let d := Module.finrank (ZMod R.p) chart.E
      let B := Module.finBasis (ZMod R.p) chart.E
      let g := signedEquations chart.E k s ord chart.advice
      let size := adviceGateBudget (2*(k+1)) k s
      ∃ (e : ℕ) (_ : 0 < e),
        let Q := R.p^e
        let hQ := pow_pos R.prime.pos e
        let width := (Q-1)*chart.degreeSum
        (∀ a : chart.E, a^Q = a) ∧
        ∃ (Ω : Index (Fin d) (Fin h) H → ZMod R.p) (star : Index (Fin d) (Fin h) H), Ω star ≠ 0 ∧
          ColumnFailure (Pin := Pin) (Wire := Wire) B H Q hQ teams r k s ord g star ∧
          ∃ (hd : d ≤ 2^(T+6)) (hH : 2*H < 2^(T+6)) (N d' gates : ℕ),
            let x : ReaderSizes := ⟨h,size,Fintype.card (G.Entry ⊕ ι),multBits,T+6,tally,d,d',word,
              R.p,Q,H,width,N⟩
            x.stagedCharge gates ≤ A*(T+1)^C ∧ ∃ circuit,
              StagedEntries (Guess (Fin h) d' (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
                B Q H hQ hd hH g chart.gadgets multBits tally (k := gates) circuit := by
  obtain ⟨A,C,reader⟩ := uniform_staged_reader.{0,0}
  refine ⟨A,C,?_⟩
  intro Pin Wire _ q k s ord R chart teams r multBits tally word T cap ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let := Fintype.ofFinite chart.E
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  intro h L H d B g size
  let := Fintype.ofFinite (DegreeMonomial (Fin (2*(k+1))) (k+1))
  have hn : 0 < h := parameterCount_pos (by omega) k s
  obtain ⟨e,he,hpower,hfix,Ω,star,hstar,_,_,fail⟩ :=
    geometric_signed_reader_fixed.{0,0,0,0,0,0} (Pin := Pin) (Wire := Wire) R.p k s ord chart.advice chart.branch B L
      (processors_fit_degree teams h r k hn)
  have hp := pow_pos R.prime.pos e
  have fieldCap : Fintype.card chart.E ≤ 2^T := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.fieldBits
  have hL : L ≤ 2^T := (Nat.le_succ L).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.monomials)
  have hS : chart.degreeSum ≤ 2^T := (Nat.le_succ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.degrees)
  have gates (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := chart.advice.equations_circuitSize ..
  obtain ⟨hd,hH,N,_,d',_,num,cost,circuit,entry⟩ := reader R.p B g chart.gadgets
    (R.p^e) L size multBits tally word T hp cap.parameters hL hS fieldCap cap.gates cap.labels
    cap.multiplicities ht hw hpower gates
  exact ⟨e,he,hfix,Ω,star,hstar,fail,hd,hH,N,d',num,cost,circuit,entry⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRealizedColumn
section
/-! # The concrete row expansion and live-column target for the fixed processor

Both equalities refer to the same programmed literals and physical wiring.
Every term records each selected parameter bit and the multiplicity of every
original scalar table position, even if that position contains zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

/-- Output required of the physical processor construction. The same placed
and programmed wiring computes the live universal-machine counts and the
numbered table polynomial. -/
structure RealizedBranchColumn (B : Module.Basis (Fin d) (ZMod p) E) (hQ : 0 < Q)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (values : Gadget → E) (hd : d ≤ 2^pin) (hH : 2*H < 2^pin)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H)
    (teamsPred r t link inner : ℕ) (Edge : Type) [Fintype Edge] where
  /-- Literal bits and every real wire index of the programmed processor input. -/
  wiring : TeamContraction.Wiring teamsPred r t ((pairedTableParameters (k+1) s+2)*pin)
    link inner (k+1) Edge
  /-- Choices left free after fixing the substituted pin. -/
  Path : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H → Type
  [pathFinite : ∀ i, Fintype (Path i)]
  /-- Powers and table occurrences seen on each physical assignment. -/
  assigned : ∀ i, Path i → Tally (Fin (teamsPred+1)) (Fin (pairedTableParameters (k+1) s))
    Gadget (Nat.clog 2 (r*(2*k+1)+1))
  /-- Equation (11.2) on the substituted pin. -/
  expansion : ∀ i, numberedSubstituted E k s ord wiring.slot
    ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode i) =
      ∑ j, monomial (assigned i j).exponents ((assigned i j).coefficient values)
  /-- Equation (11.3) on the live pin, evaluated by the same literal program. -/
  column : ∀ j, (signedContraction wiring.slot
      ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode j) : ZMod p) =
      (if j = star then 1 else 0) + ∑ i, ∑ a, entryWeight p B H Q hQ g
        (assigned i a).exponents i j ((assigned i a).coefficient values)

attribute [instance] RealizedBranchColumn.pathFinite

/-- A realized column would contradict the actual arithmetic branch at its
distinguished pin. The fixed processor must supply both displayed equalities
for this very wiring in order to invoke the contradiction. -/
theorem RealizedBranchColumn.contradiction
    {B : Module.Basis (Fin d) (ZMod p) E} {hQ : 0 < Q}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E}
    {values : Gadget → E} {hd : d ≤ 2^pin} {hH : 2*H < 2^pin}
    {star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H}
    {teamsPred r t link inner : ℕ}
    (col : RealizedBranchColumn B hQ ord g values hd hH star teamsPred r t link inner Edge)
    (fail : ColumnFailure (Pin := Fin ((pairedTableParameters (k+1) s+2)*pin))
      (Wire := Layout.Wire teamsPred r link Edge) B H Q hQ (teamsPred+1) r k s ord g star) : False := by
  obtain ⟨j,hj⟩ := fail col.wiring.slot (boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode
    col.Path (fun i a => (col.assigned i a).exponents)
    (fun i a => (col.assigned i a).coefficient values) col.expansion
  exact hj (col.column j)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedChart
section
/-! # The same finite-field scalar advice in a fixed geometric replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)

omit [Fintype ι] in
/-- The finite chart's shortening entries satisfy every integral relation in
the reference field. They occupy the first block of the shared scalar advice. -/
theorem AdvisedBranch.preserves_paid (f : MvPolynomial G.Entry ℤ)
    (h : eval₂Hom (Int.castRingHom K) G.entry f = 0) :
    eval₂Hom (Int.castRingHom chart.E) (chart.gadgets ∘ Sum.inl) f = 0 := by
  have hf := chart.preserves_tables (rename (Sum.inl : G.Entry → G.Entry ⊕ ι) f)
  simpa [AdvisedBranch.gadgets, eval₂Hom_rename, Function.comp_def, h] using hf

/-- The paid identity interpreted by the reader in this chart. Its public
histogram count, layouts and widths are those of the fixed reference identity. -/
noncomputable def AdvisedBranch.shortening : PaidIdentity chart.E D m :=
  G.specialize (chart.gadgets ∘ Sum.inl) chart.preserves_paid

omit [Fintype ι] in
/-- The reader fetches the shortening scalar at its exact joint table position. -/
theorem AdvisedBranch.shortening_entry (a : G.Entry) :
    chart.shortening.entry a = chart.gadgets (.inl a) := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenReader
section
/-! # Concrete input to the live program at a boundary point

The public program receives a distinguished index and the staged Boolean
circuit for a matrix entry. The residue eigenvector is used in the proof and
occupies no part of the processor input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- The box radius used simultaneously for the live and substituted pin. -/
noncomputable abbrev AdvisedBranch.pinRadius (chart : AdvisedBranch R) (teams r : ℕ) : ℕ :=
  radius (batchDegree teams (pairedTableParameters (k+1) s) r k) chart.degreeSum

/-- A field and pin reader, with all its concrete counting and memory resources.
The basis is shared with the matrix action. The pin only names the distinguished
coordinate, and the finite verifier accepts the matrix-entry witnesses. -/
structure ChosenReader (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    (teams r multBits tally word pin : ℕ) where
  /-- Exponent in the extraction power of the prime characteristic. -/
  power : ℕ
  positive : 0 < power
  fixes : ∀ a : chart.E, a^(R.p^power) = a
  /-- The one index that the unit branch is programmed to recognize. -/
  star : Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
    (chart.pinRadius teams r)
  rankFits : Module.finrank (ZMod R.p) chart.E ≤ 2^pin
  boxFits : 2*(chart.pinRadius teams r) < 2^pin
  /-- Cardinality of the finite interpolation field. -/
  gridCard : ℕ
  /-- Number of prime-field limbs in an interpolation-grid element. -/
  gridRank : ℕ
  /-- Length of the actual gate program supplied in the literals. -/
  gates : ℕ
  /-- Shared Boolean program reading the two pins, subtotals and finite-field guesses. -/
  circuit : BooleanTranscript.Circuit (Fin (Fintype.card
    (Board.Physical (pairedTableParameters (k+1) s) pin tally (G.Entry ⊕ ι) ⊕
      Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)))) gates
  counts : StagedEntries
    (Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
    (Module.finBasis (ZMod R.p) chart.E) (R.p^power) (chart.pinRadius teams r)
    (pow_pos R.prime.pos power) rankFits boxFits
    (signedEquations chart.E k s ord chart.advice) chart.gadgets multBits tally circuit

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The bit, register and execution cost of the actual selected reader. -/
noncomputable def ChosenReader.charge (reader : ChosenReader chart teams r multBits tally word pin) : ℕ :=
  let Q := R.p^reader.power
  let sizes : ReaderSizes :=
    ⟨pairedTableParameters (k+1) s, adviceGateBudget (2*(k+1)) k s, Fintype.card (G.Entry ⊕ ι),
      multBits, pin, tally, Module.finrank (ZMod R.p) chart.E, reader.gridRank, word, R.p, Q,
      chart.pinRadius teams r,(Q-1)*chart.degreeSum,reader.gridCard⟩
  sizes.stagedCharge reader.gates

/-- The exact typed certificate that the native packing and evaluation program
must supply on the chosen chart and reader. -/
abbrev ChosenReader.Realization {teamsPred : ℕ}
    (reader : ChosenReader chart (teamsPred+1) r multBits tally word pin)
    (t link inner : ℕ) (Edge : Type) [Fintype Edge] :=
  RealizedBranchColumn (Module.finBasis (ZMod R.p) chart.E) (pow_pos R.prime.pos reader.power)
    ord (signedEquations chart.E k s ord chart.advice) chart.gadgets reader.rankFits reader.boxFits
    reader.star teamsPred r t link inner Edge

/-- The chart construction chooses a charged reader such that a correct realization
on a specified physical wire system would give the diagonal contradiction. -/
theorem exists_chosen_reader (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
      {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)
      (teamsPred r multBits tally word T link : ℕ) (Edge : Type) [Fintype Edge],
      ReaderInputs chart (teamsPred+1) r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ∃ reader : ChosenReader chart (teamsPred+1) r multBits tally word (T+6),
        reader.charge ≤ A*(T+1)^C ∧ ∀ t inner, IsEmpty (reader.Realization t link inner Edge) := by
  obtain ⟨A,C,stage⟩ := staged_chart_data G aux
  refine ⟨A,C,?_⟩
  intro q k s ord R chart pred r mb tally word T link Edge _ inputs ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  let h := pairedTableParameters (k+1) s
  obtain ⟨e,he,fixes,_,star,_,fail,hd,hH,N,d',gates,cost,circuit,counts⟩ :=
    stage (Fin ((h+2)*(T+6))) (Layout.Wire pred r link Edge) chart (pred+1) r mb tally word T inputs ht hw
  let reader : ChosenReader chart (pred+1) r mb tally word (T+6) :=
    ⟨e,he,fixes,star,hd,hH,N,d',gates,circuit,counts⟩
  exact ⟨reader,cost,fun _ _ => ⟨fun col => col.contradiction fail⟩⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStretchAssembly
section
/-! # The final scale and quantifier inference of the border stretch theorem

The remaining program obligation has two concrete outputs on the same wired
signed machine. They are the exact polynomial expansion and the native live
column. The arithmetic branch independently rules out that pair of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical BigOperators

/-- Public physical sizes chosen for the stretch proof before the later field
and matrix pin. A team count is positive by construction. -/
structure StretchSchedule where
  /-- Exponent in the candidate gate count. -/
  σ : ℝ
  /-- Exponent in the number of processors per team. -/
  ρ : ℝ
  positive : 0 < σ
  separated : σ < ρ
  /-- One less than the number of teams. -/
  teamsPred : ℕ → ℕ
  /-- Bits on each direct exterior link per processor. -/
  link : ℕ → ℕ
  /-- Binary width of each table-entry occurrence count. -/
  multBits : ℕ → ℕ
  /-- Width of the transmitted global subtotals. -/
  tally : ℕ → ℕ
  /-- Word width of the physical RAM. -/
  word : ℕ → ℕ
  /-- Interior wire names of a single team of processors. -/
  Edge : ℕ → Type
  [finiteEdge : ∀ n, Fintype (Edge n)]
  resources : ∃ W e : ℕ, ∀ᶠ n : ℕ in atTop,
    teamsPred n + 1 + multBits n + tally n + word n ≤ W*(adviceScale σ ρ n+1)^e

attribute [instance] StretchSchedule.finiteEdge

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Native target for a fixed shortening and cube. For every sufficiently
large length, the actual packed layout, local programs and transmitted data
must produce a finite signed-path certificate. The chart and entry circuit
have a shared, length-independent polynomial resource estimate. -/
def NativeColumns (q : ℕ) (G : PaidIdentity K D m) (aux : ι → K) (S : StretchSchedule) : Prop :=
  ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop,
    let r := stretch S.ρ n
    let s := stretch S.σ n
    let T := f (adviceScale S.σ S.ρ n)
    ∀ k, k+1 = n → ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ReaderInputs chart (S.teamsPred n+1) r (S.multBits n) T →
      S.tally n ≤ T → S.word n ≤ T →
      ∀ reader : ChosenReader chart (S.teamsPred n+1) r (S.multBits n) (S.tally n) (S.word n) (T+6),
        reader.charge ≤ A*(T+1)^C →
        ∃ t inner, Nonempty (reader.Realization t (S.link n) inner (S.Edge n))

/-- Once the native construction supplies its physical column, the same
`σ` works for all fields of the given characteristic. -/
theorem stretch_of_native_columns (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type*) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^S.σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨W,e,hphysical⟩ := S.resources
  let physical n := S.teamsPred n+1+S.multBits n+S.tally n+S.word n
  obtain ⟨f,hf,_,supply⟩ := eventually_reader_inputs q G aux S.positive S.separated physical hphysical
  obtain ⟨A,C,chooseReader⟩ := exists_chosen_reader G aux
  apply stretch_bound_of_exclusion
  filter_upwards [supply,run f hf A C,eventually_ge_atTop 1] with n provide execute hn
  intro small
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)) := (Fintype.equivFin _).trans
    (finCongr (by simp [Nat.mul_comm]))
  let n := k+1
  let r := stretch S.ρ n
  let s := stretch S.σ n
  let T := f (adviceScale S.σ S.ρ n)
  obtain ⟨room,charts⟩ := provide
  have ht : S.tally n ≤ T := (show S.tally n ≤ physical n by dsimp [physical]; omega).trans room
  have hw : S.word n ≤ T := (show S.word n ≤ physical n by dsimp [physical]; omega).trans room
  obtain ⟨R,chart,inputs⟩ := charts k rfl s le_rfl (S.teamsPred n+1) (by dsimp [physical,n]; omega)
    (S.multBits n) (by dsimp [physical,n]; omega) ord F small
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  obtain ⟨reader,cost,excluded⟩ := chooseReader chart (S.teamsPred n) r (S.multBits n)
    (S.tally n) (S.word n) T (S.link n) (S.Edge n) inputs ht hw
  obtain ⟨t,inner,col⟩ := execute k rfl ord R chart inputs ht hw reader cost
  exact (excluded t inner).false col.some

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedPowerBounds
section
/-! # Box and binary word bounds for the actual assigned parameter powers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResidueIndex
open scoped BigOperators Classical

variable {Gadget : Type*} {teams h k r : ℕ}

/-- The real weighted use bits give the degree bound of the residue chart
for every assigned term, including unrestricted and repeated occurrences. -/
theorem Tally.assigned_degree (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) :
    t.exponents.degree ≤ batchDegree teams h r k := by
  simpa only [Tally.exponents,batchDegree,Fintype.card_fin] using exponent_degree_le t.powers

/-- The true parameter shift lies in the chart box on all coordinates. -/
theorem Tally.assigned_shift (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) (deg : ℕ) :
    Fits (radius (batchDegree teams h r k) deg) (parameterShift t.exponents) := by
  intro i
  have hl := t.assigned_degree
  cases i with
  | none =>
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ 0 ∧ 0 ≤ _
    omega
  | some i =>
    have hμ := (Finsupp.le_degree i t.exponents).trans hl
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ (t.exponents i : ℤ) ∧
      (t.exponents i : ℤ) ≤ radius (batchDegree teams h r k) deg
    unfold radius
    omega

/-- At the source schedule, the full degree, even when all grammar slots
are selected, is bounded by a fixed polynomial in the batch input length. -/
theorem assigned_degree_polynomial (teams r k s : ℕ) (hr : 1 ≤ r)
    (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1) :
    batchDegree teams (pairedTableParameters (k+1) s) r k ≤ 288*(r*(k+1)+1)^7 := by
  let M := r*(k+1)+1
  have hM : 0 < M := Nat.succ_pos _
  have hn : k+1 ≤ M := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have hsum : 2*(k+1)+s+1 ≤ 4*M := by change s ≤ M at hs; omega
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by decide)
  have hh : pairedTableParameters (k+1) s ≤ 72*M^5 := by
    calc
      _ ≤ (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 :=
        pairedTableParameters_le _ _
      _ ≤ (4*M)*(2*M) + M^2*(4*M)^3 :=
        Nat.add_le_add (Nat.mul_le_mul hsum (Nat.mul_le_mul_left 2 hn))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hsum _))
      _ = 8*M^2+64*M^5 := by ring
      _ ≤ _ := by omega
  have hinput : r*(2*k+1)+1 ≤ 2*M := by
    dsimp [M]
    nlinarith
  have hw : 2^Nat.clog 2 (r*(2*k+1)+1)-1 ≤ 4*M := by
    have hp : 2^Nat.clog 2 (r*(2*k+1)+1) < 2*(r*(2*k+1)+1) :=
      TeamSorting.padding_lt_twice (Nat.succ_pos _)
    omega
  calc
    _ ≤ (M*(72*M^5))*(4*M) := Nat.mul_le_mul (Nat.mul_le_mul ht hh) hw
    _ = _ := by ring

/-- Each numbered parameter word in the live residue call therefore fits
the same physical word capacity used by the genuine RAM and tally header. -/
theorem Tally.assigned_power_lt {s tally : ℕ}
    (t : Tally (Fin teams) (Fin (pairedTableParameters (k+1) s)) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
    (hr : 1 ≤ r) (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1)
    (room : 288*(r*(k+1)+1)^7 < 2^tally) (i : Fin (pairedTableParameters (k+1) s)) :
    t.exponents i < 2^tally :=
  (Finsupp.le_degree i t.exponents).trans_lt
    (t.assigned_degree.trans_lt ((assigned_degree_polynomial teams r k s hr ht hs).trans_lt room))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledSizes
section
/-! # Physical sizes of the fixed diagonal processor program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- The actual §7 RAM address logarithm is controlled by the branch advice
scale even when the batch size is stretched exponential. -/
theorem logWidth_le_adviceScale (σ ρ : ℝ) (n : ℕ) :
    logWidth (stretch ρ n) n ≤ adviceScale σ ρ n + 1 := by
  let r := stretch ρ n
  have hlog : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  change logWidth r n ≤ _
  rw [hlog]
  refine (Nat.clog_le_of_le_pow (show 2*n*r ≤ 2^(1+n+Nat.clog 2 (r+1)) from ?_)).trans ?_
  · rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      ((Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _))
  · unfold adviceScale
    dsimp [r]
    omega

/-- A concrete schedule uses the source team count and exterior width,
logarithmic-power counter words, and the actual sorter and state-frame
wire names. Register count and all powers are fixed by the program. -/
noncomputable def physicalSchedule {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ) : StretchSchedule where
  σ := σ
  ρ := ρ
  positive := hσ
  separated := hσρ
  teamsPred n := teams α τ K n - 1
  link n := TeamScales.link (τ/5) (teams α τ K n) n
  word n := logWidth (stretch ρ n) n ^ wordDegree
  tally n := logWidth (stretch ρ n) n ^ tallyDegree
  multBits n := logWidth (stretch ρ n) n ^ multDegree
  Edge n := let r := stretch ρ n
            let w := logWidth r n ^ wordDegree
            Wires.Edge r reg w (Wires.sortExponent (block (τ/5) n)) (w+1)
  resources := by
    let d := max 1 (max wordDegree (max tallyDegree multDegree))
    refine ⟨4,d,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let M := adviceScale σ ρ n + 1
    have hM : 0 < M := Nat.succ_pos _
    have hlength : n < M := by dsimp [M,adviceScale]; omega
    have hnreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have htReal : (teams α τ K n : ℝ) ≤ n := (teams_le hK hn hτ hg).trans
      ((Real.rpow_le_rpow_of_exponent_le hnreal hα).trans_eq (Real.rpow_one _))
    have ht : teams α τ K n ≤ n := by exact_mod_cast htReal
    have hp (j : ℕ) (hj : j ≤ d) : logWidth (stretch ρ n) n ^ j ≤ M ^ d :=
      (Nat.pow_le_pow_left (logWidth_le_adviceScale σ ρ n) _).trans (Nat.pow_le_pow_right hM hj)
    have hw := hp wordDegree (by dsimp [d]; omega)
    have hcount := hp multDegree (by dsimp [d]; omega)
    have htot := hp tallyDegree (by dsimp [d]; omega)
    have hMp : M ≤ M^d := Nat.le_self_pow (by dsimp [d]; omega) _
    change teams α τ K n - 1 + 1 + _ + _ + _ ≤ 4*M^d
    omega

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrimeFieldStretch
section
/-! # The profile-shortening hypothesis and the degree-component size in Theorem 3.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Crossing Diagonal Filter MvPolynomial

/-- Normalizing a shortening can increase its terminal multiplicity. Quantifying
over multiplicities gives exactly the paper's existential shortening hypothesis.
The closure over the algebraically closed ground field gives the same minimum
gate count as the geometric closure used by the residue construction. -/
theorem primeFieldStretch_iff_profile (K : Type) [Field K] :
    PrimeFieldStretch K ↔
      (HasProfileShortening (AlgebraicClosure K) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
          groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))) := by
  simp only [← borderSize_eq_groundBorderSize]
  constructor
  · intro stretch small
    obtain ⟨D,hD,m,hm,identity⟩ := (hasProfileShortening_iff_paid _).mp small
    exact stretch D hD m hm identity
  · intro stretch D hD m hm identity
    exact stretch ((hasProfileShortening_iff_paid _).mpr ⟨D,hD,m,hm,identity⟩)

/-- An installed native column for each paid identity supplies the stretch
lemma with the exponent of the schedule selected for that identity. -/
theorem primeFieldStretch_of_native_columns (K : Type) [Field K] (q : ℕ) [CharP K q]
    (construct : ∀ D ≥ 2, ∀ m > 0, ∀ G : PaidIdentity (AlgebraicClosure K) D m,
      ∃ (ι : Type) (enumeration : Fintype ι) (aux : ι → AlgebraicClosure K) (S : StretchSchedule),
        @NativeColumns (AlgebraicClosure K) _ D m ι enumeration q G aux S) : PrimeFieldStretch K := by
  rintro D hD m hm ⟨G⟩
  obtain ⟨ι,enumeration,aux,S,run⟩ := construct D hD m hm G
  let : Fintype ι := enumeration
  exact ⟨S.σ,S.positive,stretch_of_native_columns q G aux S run (AlgebraicClosure K)⟩

end Rate

end BorderVNP
end Computability
end OAI
end
