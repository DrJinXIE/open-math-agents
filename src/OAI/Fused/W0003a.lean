-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0379
import OAI.Fused.B0374x1

-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseReconstruction
section
/-! # Reconstructing the actual sorted physical successor and its saved state

The compiled pass is chosen at the public capacities before the input packs,
moved cable labels, placement, or histogram. Its single flag tests the actual
count tuple. For that tuple its output is a ready occupied segment table of
the physically produced and densely saved successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Cover.AddressCircuit Crossing Epoch Packing Shortening Catalog StaticRows CombiningStep
open BankCircuit PublicRelative PublicSegments VPVNP.VerifierNetwork ParseBatchSort DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K]
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- One Boolean frame on the genuinely occupied rows, uniformly over the disjoint
child inputs and the selection of each public profile at those inputs. -/
theorem reconstruct_saved (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies nSites M nSeeds k w : ℕ), 1 ≤ d → (hl : lev+1 = d+2*pat.depth) →
      let Seed := (Cube D → Deck (lev+1)) × B
      ∀ {σ : Type} [Fintype σ] (pins : PublicPopulation.Pins (Fin M) σ k w) (col : Columns σ M D w)
      (code : Seed ↪ Fin (2^k)) (seed : Seed ≃ Fin nSeeds) (perm : Fin D → Equiv.Perm Seed)
      (guess : Seed → Fin e.count → Fin w → σ) (home : Fin nSites → Fin copies)
      (geo : Frame σ (BatchPorts q pat S d copies nSites nSeeds)),
      nSeeds ≤ 2^w → siteCapacity e nSites nSeeds ≤ 2^w → edgeCapacity e M nSeeds ≤ 2^w →
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ f : Frame σ ((Fin (edgeCapacity e M nSeeds) ⊕
          Raw Data (siteCapacity e nSites nSeeds) (edgeCapacity e M nSeeds) w w) ⊕ Unit),
        f.size ≤ geo.size + roundSourceCost (Fintype.card Seed) D M k w C E C' E' e.count
          (PublicPopulation.offsets pins).size (PublicPopulation.frame pins code).size +
          ((1+siteCapacity e nSites nSeeds)*G*(d+1)^H +
            (PublicEndpoints.Successor.cost e M nSeeds w + 3*edgeCapacity e M nSeeds)) ∧
      ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
        (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option Seed)
        (positive : (raw child).layout.Edge → Bool)
        (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
          perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
        let s : Stage m B lev child := ⟨M,slot,bin,perm,positive,g⟩
        ∀ (old : (raw child).layout.Site ↪ Fin nSites)
          (dummy : Fin (edgeCapacity e M nSeeds) → SiteShape e s.input Seed) (x : σ → Bool),
          Ready e pins col code seed (raw child) bin positive old slot dummy x →
          (f.eval x (.inr ()) = true ↔ Accepted e s.matched (fun a t l => x (guess a t l))) ∧
          ∀ (p : PublicPlacement pat S s.input s.label s.perm lev s.placed),
            PlacementReads s.input s.label s.perm enum pat S home s.placed p old seed.toEmbedding (geo.eval x) →
            ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => x (guess a t j))) →
              (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                (segmentField enum (pat.nextSites e S) hl) (f.eval x ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := checked_geometry_frames enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P _ bits d lev prior copies nSites M nSeeds k w hd hl Seed σ _ pins col code seed perm guess home geo hn hs hc Data
  obtain ⟨f,hf,check⟩ := make (A := Seed) (P := Fin copies × P) (bits := fun i => bits i.2) d hd
    copies nSites M nSeeds k w pins col code seed perm guess home geo hn hs hc
  refine ⟨f,hf,?_⟩
  intro child slot bin positive g s old dummy x hx
  obtain ⟨flag,next⟩ := check (raw child) bin positive old slot x dummy hx
  refine ⟨flag,?_⟩
  intro pub reads hist histValue
  have h := next lev hl g pub reads (0,false) hist histValue
  exact Directory.reads_dense _ _ _ ⟨h.1,h.2⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel
section
/-! # One physical cut, guarded by the guessed count words

The actual computed numeric directory and site mover share a single prefix.
The separate input block contains exactly the profile count bits. All
successor fields, the presence column and the validity bit are produced on
the saved physical ordering of the selected dense crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindex the physical numeric directory operand wires. -/
def mapPins {U σ τ : Type*} {k w : ℕ} (f : σ → τ) (p : PublicPopulation.Pins U σ k w) :
    PublicPopulation.Pins U τ k w where
  active := f ∘ p.active
  key u := f ∘ p.key u
  width u := f ∘ p.width u

/-- Reindex the old cable directory operand wires. -/
def mapColumns {σ τ : Type*} {M D w : ℕ} (f : σ → τ) (c : Columns σ M D w) : Columns τ M D w where
  occupied := f ∘ c.occupied
  positive := f ∘ c.positive
  endpoint u s := f ∘ c.endpoint u s
  padding r := f ∘ c.padding r

/-- Reindexing the physical operands along a wire inclusion preserves every
numeric, presence and padding assertion. -/
theorem ready_map {D m M V seeds k w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ τ : Type*} {A : Type} {P : Type*} {bits : P → ℕ}
    (f : σ → τ) (p : PublicPopulation.Pins (Fin M) σ k w) (c : Columns σ M D w)
    (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (N : Pack D P bits K)
    (bin : N.layout.Edge → Option A) (orient : N.layout.Edge → Bool)
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin M)
    (dummy : Fin (edgeCapacity e M seeds) → SiteShape e (densePack N slot) A)
    (x : τ → Bool) (h : Ready e p c code seed N bin orient old slot dummy (x ∘ f)) :
    Ready e (mapPins f p) (mapColumns f c) code seed N bin orient old slot dummy x :=
  ⟨⟨h.population.active,h.population.absent,h.population.address,h.population.width⟩,
    h.room,h.widths,h.occupied,h.orientation,h.endpoints,h.padding⟩

/-- Source-independent tuple of guessed profile words. -/
abbrev Words (A : Type*) (terms w : ℕ) := A × Fin terms × Fin w

/-- Pair the common computed directory with the raw guess wires. Each
computed prefix gate appears just once. -/
noncomputable def withWords {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : Frame (X ⊕ W) ((Table ⊕ Geo) ⊕ W) :=
  parallelFrame (f.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- Appending the guesses uses the very same gates. -/
theorem withWords_size {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : (withWords (W := W) f).size = f.size := by simp [withWords]

/-- Exact input interpretation of the checked dense successor. -/
theorem withWords_eval {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) (x : X → Bool) (word : W → Bool) :
    (withWords f).eval (Sum.elim x word) = Sum.elim (f.eval x) word := by
  funext j
  rcases j with j | j
  · simp only [withWords,parallelFrame_eval_inl,Frame.subst_eval,Sum.elim_inl]
    congr 1
    funext i
    simp
  · simp [withWords]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- The shared numeric and geometric preparation is used exactly once before
checking the count guesses and saving the occupied successor rows. -/
theorem prepared_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies V M seeds k w : ℕ), 1 ≤ d → (hl : lev+1=d+2*pat.depth) →
      let A := (Cube D → Deck (lev+1)) × B
      let Geo := BatchPorts q pat S d copies V seeds
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∀ {X Table : Type} [Fintype X] [Fintype Table] (pre : Frame X (Table ⊕ Geo))
        (p : PublicPopulation.Pins (Fin M) Table k w) (col : Columns Table M D w)
        (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (perm : Fin D → Equiv.Perm A)
        (home : Fin V → Fin copies),
        seeds ≤ 2^w → siteCapacity e V seeds ≤ 2^w → edgeCapacity e M seeds ≤ 2^w →
        let route : Table → (Table ⊕ Geo) ⊕ Words A e.count w := Sum.inl ∘ Sum.inl
        ∃ f : Frame (X ⊕ Words A e.count w) ((Fin (edgeCapacity e M seeds) ⊕
            Raw Data (siteCapacity e V seeds) (edgeCapacity e M seeds) w w) ⊕ Unit),
          f.size ≤ pre.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
            (PublicPopulation.offsets (mapPins route p)).size (PublicPopulation.frame (mapPins route p) code).size +
            ((1+siteCapacity e V seeds)*G*(d+1)^H + (PublicEndpoints.Successor.cost e M seeds w+3*edgeCapacity e M seeds)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
            (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option A)
            (pos : (raw child).layout.Edge → Bool)
            (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
              perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
            let s : Stage m B lev child := ⟨M,slot,bin,perm,pos,g⟩
            ∀ (old : (raw child).layout.Site ↪ Fin V) (dummy : Fin (edgeCapacity e M seeds) → SiteShape e s.input A)
              (x : X → Bool) (z : Words A e.count w → Bool),
              Ready e p col code seed (raw child) bin pos old slot dummy (pre.eval x ∘ Sum.inl) →
              let y := f.eval (Sum.elim x z)
              (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
              ∀ (pub : PublicPlacement pat S s.input s.label s.perm lev s.placed),
                PlacementReads s.input s.label s.perm enum pat S home s.placed pub old seed.toEmbedding (pre.eval x ∘ Sum.inr) →
                ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
                  (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                    (segmentField enum (pat.nextSites e S) hl) (y ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := reconstruct_saved enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P instB bits d lev prior copies V M seeds k w hd hl A Geo Data X Table instX instTable pre
    p col code seed perm home hn hv he route
  let full := (Table ⊕ Geo) ⊕ Words A e.count w
  let geo : Frame full Geo := Frame.initial (Sum.inl ∘ Sum.inr)
  let word := fun (a : A) (t : Fin e.count) (j : Fin w) => (Sum.inr (a,t,j) : full)
  obtain ⟨check,hs,out⟩ := make d lev prior copies V M seeds k w hd hl (mapPins route p) (mapColumns route col)
    code seed perm word home geo hn hv he
  let f := check.subst (withWords pre)
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,withWords_size]
    simp only [geo,Frame.initial_size,zero_add] at hs
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hs pre.size
  intro child slot bin pos g s old dummy x z ready y
  let b : full → Bool := Sum.elim (pre.eval x) z
  have right : geo.eval b = pre.eval x ∘ Sum.inr := by funext j; simp [geo,b]
  have yread : y = check.eval b := by funext j; rw [show y j=f.eval (Sum.elim x z) j from rfl,Frame.subst_eval,withWords_eval]
  have rr := ready_map e route p col code seed (raw child) bin pos old slot dummy b ready
  obtain ⟨flag,next⟩ := out child slot bin pos g old dummy b rr
  rw [yread]
  refine ⟨flag,?_⟩
  intro pub hgeo hist vals
  rw [← right] at hgeo
  exact next pub hgeo hist vals

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptTransport
section
/-! # Passing the same physical labels and raw wires to the circuit depth -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog PreparedBins
open PublicSegments PublicRelative PackMotions Packing Hecke PublicPopulation PublicDirectory DirectoryCircuit StaticRows
open scoped Classical BorderVNP.Epoch.Cube

/-- Reading a classified table at an equal depth preserves its chosen lifts and kinds. -/
theorem physical_atLevel {D q copies V E k w a b : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) a → Data) (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a) (L : Labels B input active sites)
    (slot : (parallelPacks input).layout.Edge ↪ Fin E) (x : Classified Data (↥B.types) V E k w → Bool)
    (ha : 0<a) (level : a=b) (read : PhysicalReads B enum ha field input active sites L slot x) :
    PhysicalReads B enum (by omega) (fieldAtLevel level field) input active (fun i v => levelCast level (sites i v))
      (Labels.transport B L level) slot x := by
  cases level
  exact read

/-- Two rewritings of the integer depth compose to one direct rewiring. -/
theorem fieldAtLevel_trans {Site I Data : Type*} {a b c : ℕ} (ab : a=b) (bc : b=c)
    (field : FieldBit Site I a → Data) : fieldAtLevel bc (fieldAtLevel ab field) = fieldAtLevel (ab.trans bc) field := by
  cases ab; cases bc; rfl

/-- Cast the classified data of the actual child packs into the stage's input
level expression without changing any semantic cable tag or stable row. -/
theorem child_reads_atLevel {D q n lev d copies V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D) {Data P : Type} {bits : P → ℕ} {K : Type*}
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (slot : (parallelPacks fun i => (child i).pack).layout.Edge ↪ Fin E)
    (y : Classified Data (↥B.types) V E w w → Bool)
    (hd : 1 ≤ d) (level : lev+1=d+2*n)
    (read : PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field)
      (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L slot y) :
    let hl := congrArg (·+2*n) level
    PhysicalReads B enum (by omega) (fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field)
      (fun i => (child i).pack) (fun i => (child i).active) (fun i v => levelCast hl (childSites child i v))
      (Labels.transport B L hl) slot y := by
  intro hl
  have h := physical_atLevel B enum _ _ _ _ L slot y (by omega) hl read
  rw [fieldAtLevel_trans] at h
  exact h

/-- Reindexing every absolute seed by its equal quotient depth preserves the
numeric population, the physical code, and the padding source pointer. -/
theorem ready_atLevel {D m V E seeds k w a b : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ T P : Type} {bits : P → ℕ} (level : a=b) (p : Pins (Fin E) σ k w) (col : Columns σ E D w)
    (code : ((Cube D → Deck b) × T) ↪ Fin (2^k)) (seed : ((Cube D → Deck b) × T) ≃ Fin seeds)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option ((Cube D → Deck a) × T))
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin E) (dummy : Fin E → N.layout.Site)
    (x : σ → Bool) (r : Ready e p col code seed N (fun z => (bin z).map (seedLevel level))
      (fun _ => true) old slot (nextDummy e N slot dummy seed) x) :
    Ready e p col ((seedLevel level).toEmbedding.trans code) ((seedLevel level).trans seed) N bin
      (fun _ => true) old slot (nextDummy e N slot dummy ((seedLevel level).trans seed)) x := by
  cases level
  simpa [seedLevel] using r

/-- The moved-bin computation at the numerical level sends every genuine
physical tag through the same finite seed equivalence. -/
theorem tags_atLevel {D copies a b n m : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : a=b) {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (a+2*n))
    (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) a n) :
    let L' := Labels.transport B L (congrArg (·+2*n) level)
    let pick := fun i => sampledChoice index (ω i)
    jointBin input (B.tag (d := b) input active L'.kind L'.lift)
      (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast level ((ω i).2.2 j))) =
      fun z => ((jointBin input (B.tag (d := a) input active L.kind L.lift) ω) z).map (seedLevel level) := by
  cases level
  intro L' pick
  have h : (fun i => ((index (pick i)).1,(index (pick i)).2,fun j => deckCast rfl ((ω i).2.2 j))) = ω := by
    funext i
    rw [show index (pick i) = ((ω i).1,(ω i).2.1) from index.apply_symm_apply _]
    rfl
  rw [h]
  funext z
  change (jointBin input (B.tag input active L.kind L.lift) ω z) =
    (jointBin input (B.tag input active L.kind L.lift) ω z).map _
  cases jointBin input (B.tag input active L.kind L.lift) ω z <;> rfl

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDenseReceiptBackend
section
/-! # Checked dense successor on the selected joint geometric and numeric input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicRoundInput PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D n m lev d copies V E w seeds : ℕ} [NeZero D]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Copy number in an evenly padded public table. -/
def copyOf {k v : ℕ} (i : Fin (k*v)) : Fin k := (finProdFinEquiv.symm i).1

/-- The table of a physical site or cable reports the correct owning copy. -/
theorem copyOf_parallelName {k v : ℕ} {T : Fin k → Type*} (id : ∀ i, T i ↪ Fin v) (z : Σ i, T i) :
    copyOf (parallelName id z) = z.1 := congrArg Prod.fst (unflat_flat z.1 _)

/-- Count inputs are indexed by actual cover tile, relative bin and paid
term. The program reads a full binary multiplicity at each of these names. -/
abbrev Seed (lev : ℕ) := (Cube D → Deck (lev+1)) × B.Bin

/-- Shared classifier, selected motion, and the saved sparse fields. -/
noncomputable abbrev Shared (Data : Type) (d n copies V E w : ℕ) :=
  Source Data (↥B.types) (Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
    (Fintype.card (Cube D)) (d+2*n) copies (copies*V) (copies*E) w

/-- The site's finite catalog and exact target address on the next step. -/
noncomputable abbrev Payload (d n : ℕ) :=
  ProductSlots (Fintype.card (Cube D)) (d+2*n) ⊕ ↥((sitePattern (n := n) B).nextSites e S)

/-- All sparse successor wires and the profile check. -/
noncomputable abbrev Result (d n copies V E seeds w : ℕ) :=
  (Fin (edgeCapacity e (copies*E) seeds) ⊕
    Raw (Payload B e d n) (siteCapacity e (copies*V) seeds) (edgeCapacity e (copies*E) seeds) w w) ⊕ Unit

/-- Address width of a numeric seed name in the selected physical row table. -/
noncomputable abbrev numericWidth (d n : ℕ) :=
  Nat.clog 2 (Fintype.card B.Bin) + keyWidth (Fintype.card (Cube D)) (d+2*n)

/-- The complete classified cable table consumed by the checked dense cut. -/
noncomputable abbrev NumericTable (Data : Type) (d n copies V E w : ℕ) :=
  Table (Shared B Data d n copies V E w) (copies*E) (numericWidth B d n)

/-- Active bits, stable moved bin keys, and true widths of the attained physical cables. -/
noncomputable def numericPins {Data : Type} (d n copies V E w : ℕ) {lev : ℕ} (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data) :
    PublicPopulation.Pins (Fin (copies*E)) (NumericTable B Data d n copies V E w) (numericWidth B d n) w :=
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let pins := jointPins (V := copies*V) (k := w) (w := w) B (factorEnum D) (copyOf (k := copies) (v := E))
    deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  populationPins (Sum.inr ∘ pins.live) oldField

/-- The old occupancy, orientation, endpoints and padding columns beside the numeric keys. -/
noncomputable def numericColumns (Data : Type) (d n copies V E w : ℕ) :
    Columns (NumericTable B Data d n copies V E w) (copies*E) D w := columns occupied oldField

/-- Numeric code of the absolute tile and relative bin at the actual geometric level. -/
noncomputable def numericCode {lev d n : ℕ} (level : lev+1=d+2*n) :
    Seed B lev ↪ Fin (2^numericWidth B d n) :=
  (seedLevel level).toEmbedding.trans (addressCode (factorEnum D) (binCode B.Bin))

private noncomputable def retainedTable {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    Frame (X ⊕ Word) (Table ⊕ Out) :=
  (check.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).subst (withWords pre)

private theorem retainedTable_size {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out) :
    (retainedTable pre check).size = pre.size+check.size := by
  simp only [retainedTable,Frame.subst_size,withWords_size,Frame.select_size,Frame.withInput_size]

private theorem retainedTable_eval {X Table Geo Word Out : Type} [Fintype X] [Fintype Table] [Fintype Geo]
    [Fintype Word] [Fintype Out] (pre : Frame X (Table ⊕ Geo)) (check : Frame ((Table ⊕ Geo) ⊕ Word) Out)
    (x : X → Bool) (z : Word → Bool) :
    (retainedTable pre check).eval (Sum.elim x z) =
      Sum.elim (pre.eval x ∘ Sum.inl) (check.eval (Sum.elim (pre.eval x) z)) := by
  funext i; cases i <;> simp [retainedTable,withWords_eval]

variable {Data : Type} [Fintype Data]

set_option maxHeartbeats 1800000 in
/-- For any geometric installation returned for the selected labels and
samples, one common circuit checks the words and saves its actual dense
successor. The old site's payload is only read at genuinely occupied IDs. -/
def BackendReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let y := f.eval (Sum.elim x z)
        (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl)

set_option maxHeartbeats 1800000 in
/-- The numeric table and the dense successor are certified together on the selected
labels, motions, placed stage, and exact same guess word. -/
def BackendTableReads (P : Type) (bits : P → ℕ) (level : lev+1=d+2*n)
    (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
    (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds)
    (f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w)) : Prop :=
  ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*n))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (occ : Fin (copies*E) → Bool) (oldRaw : Raw Data (copies*V) (copies*E) w w → Bool)
    (cls : Classified Data (↥B.types) (copies*V) (copies*E) w w → Bool)
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n),
    let old := parallelName site
    let slot := parallelName row
    let hole := parallelDummy dummy
    let physSeed := (seedLevel level).trans seed
    let nextHole := nextDummy e (raw child) slot hole physSeed
    let enum := factorEnum D
    let pick := fun i => sampledChoice (candidateEnum D n) (ω i)
    let shift := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (Sum.elim occ oldRaw) (Sum.elim (motionWires enum pick shift) cls)
    (∀ j, occ j = true ↔ j ∈ Set.range slot) →
    SegmentReady S (raw child).layout old slot hole (fun v => (child v.1).site v.2) field
      (fun c => (child c.1).charged c.2) oldRaw →
    PhysicalReads B enum (by omega) (fieldAtLevel (Nat.add_right_comm lev (2*n) 1) field) (fun i => (child i).pack)
      (fun i => (child i).active) (childSites child) L slot cls →
    ∀ (maxWidth : ℕ), (∑ c, (raw child).layout.width c) ≤ maxWidth →
      Nat.clog 2 (widthMultiplier e*maxWidth+1) ≤ w →
    ∀ (g : B.DensePlacement child L ω slot m),
      g.old = movedOld (fun i => (child i).pack) ω (childSites child) →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      let s := B.densePlacedStep child L ω slot g
      ∀ z : Words (Seed B lev) e.count w → Bool, let output := f.eval (Sum.elim x z)
        let y := output ∘ Sum.inr
        Ready e (numericPins B d n copies V E w level field) (numericColumns B Data d n copies V E w)
          (numericCode B level) physSeed (raw child) (B.publicBin child L ω) (fun _ => true) old slot nextHole
          (output ∘ Sum.inl) ∧
        ((y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
          (s.directory e old physSeed.toEmbedding nextHole hist).dense.Reads ((sitePattern (n := n) B).nextSites e S)
            (segmentField enum ((sitePattern (n := n) B).nextSites e S) level) (y ∘ Sum.inl))

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_table_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ pf : Frame (Shared B Data d n copies V E w) (NumericTable B Data d n copies V E w),
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (NumericTable B Data d n copies V E w ⊕ Result B e d n copies V E seeds w),
          pf.size ≤ f.size ∧ (∀ x z, f.eval (Sum.elim x z) ∘ Sum.inl = pf.eval x) ∧ (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendTableReads B e P bits level field seed f := by
  let enum := factorEnum D
  let index := candidateEnum D n
  let pat := sitePattern (n := n) B
  obtain ⟨C,p,prepare⟩ := ready_from_classified_frames e B enum index
  obtain ⟨U,a,U',a',G,b,compile⟩ := prepared_frames e enum pat S hm
  obtain ⟨F,s,budget⟩ := round_cost_polylog e U a U' a' G b
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  let deep := fieldAtLevel (show lev+2*n+1=d+2*n+2*n by omega) field
  let physSeed := (seedLevel level).trans seed
  let code := (seedLevel level).toEmbedding.trans (addressCode enum (binCode B.Bin))
  let radius := fun t : B.types => t.val.radius
  let perm := CanonicalPlacement.perm (T := Cube D → Deck (lev+1)) radius B.chart
  let k := Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)
  let pins := jointPins (V := copies*V) (k := w) (w := w) B enum (copyOf (k := copies) (v := E)) deep (M := Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)))
  let src := Shared B Data d n copies V E w
  let table := Table src (copies*E) k
  let num : Pins (Fin (copies*E)) table k w := populationPins (Sum.inr ∘ pins.live) oldField
  let col : Columns table (copies*E) D w := columns occupied oldField
  obtain ⟨pre,preSize,preOut⟩ := prepare d hd Data (copies*V) (copies*E) w copies seeds copyOf deep seed
  let geo := BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds
  let identity := Frame.initial (id : table ⊕ geo → table ⊕ geo)
  obtain ⟨check,size,correct⟩ := compile (B := B.Bin) (P := P) (bits := bits) d lev (lev+2*n) copies
    (copies*V) (copies*E) seeds k w hd level identity num col code physSeed perm copyOf hn hs he
  let f := retainedTable pre check
  let pf := pre.select Sum.inl
  refine ⟨pf,f,?_,?_,?_,?_⟩
  · exact (Frame.select_size pre Sum.inl).le.trans ((Nat.le_add_right _ _).trans_eq (retainedTable_size pre check).symm)
  · intro x z
    funext j
    exact (congrFun (retainedTable_eval pre check x z) (.inl j)).trans (Frame.select_eval pre Sum.inl x j).symm
  · intro l hdl words guesses
    have card : Fintype.card (Seed B lev) = seeds := (Fintype.card_congr physSeed).trans (Fintype.card_fin seeds)
    let route : table → (table ⊕ BatchPorts (Fintype.card (Cube D)) pat S d copies (copies*V) seeds) ⊕
        Words (Seed B lev) e.count w := Sum.inl ∘ Sum.inl
    have part := budget (copies*E) (copies*V) k w d l (mapPins route num) code (by omega) hdl (by rwa [card]) guesses
    rw [card] at part
    have ca : Fintype.card ((Cube D → Deck (lev+1)) × B.Bin) = seeds := card
    rw [ca] at size
    simp only [identity,Frame.initial_size,zero_add] at size
    have hsize := Nat.add_le_add preSize (size.trans (by simpa only [Nat.add_assoc] using part))
    exact (retainedTable_size pre check).le.trans (by simpa only [Nat.add_assoc] using hsize)
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read bound total room g hold hchart hproj stage z output y
  let L' := Labels.transport B L (congrArg (·+2*n) level)
  obtain ⟨numeric,geo⟩ := preOut (fun i => (child i).pack) (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v))
    (fun i => (child i).active) L' old slot hole occ oldRaw cls (copyOf_parallelName row) present ready.names
    (child_reads_atLevel B enum field child L slot cls hd level read) pick shift bound total room
  have tags := tags_atLevel B index level (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L ω
  change Ready e num col (addressCode enum (binCode B.Bin)) seed (raw child) _ _ old slot _ (pre.eval x ∘ Sum.inl) at numeric
  have hh : jointTags B (fun j => (index j).1) (fun j => (index j).2) (fun i => (child i).pack) (fun i => (child i).active)
      (fun i v => levelCast (congrArg (·+2*n) level) (childSites child i v)) L' pick shift =
      fun c => (B.publicBin child L ω c).map (seedLevel level) := tags
  rw (config := {transparency := .all}) [hh] at numeric
  have phys := ready_atLevel e level num col (addressCode enum (binCode B.Bin)) seed (raw child)
    (B.publicBin child L ω) old slot hole (pre.eval x ∘ Sum.inl) numeric
  let mem := fun i v => ready.valid ⟨i,v⟩
  let pub := B.densePublicPlacement child stage ω mem hold hchart hproj
  obtain ⟨valid,payload⟩ := ready.fields_atLevel (show lev+2*n+1=d+2*n+2*n by omega)
  have siteRead := dense_preFields_reads B child stage ω mem hold hchart hproj enum index hd level copyOf old
    (copyOf_parallelName site) seed deep oldRaw valid payload
  have gread : PlacementReads stage.input stage.label stage.perm enum pat S copyOf stage.placed pub old
      physical.toEmbedding (pre.eval x ∘ Sum.inr) := geo ▸ siteRead
  have pass : identity.eval (pre.eval x) = pre.eval x := funext (Frame.initial_eval id _)
  have checked := correct child slot (B.publicBin child L ω) (fun _ => true) g old nextHole (pre.eval x) z
  rw [pass] at checked
  have ⟨flag,next⟩ := checked phys
  have actual := retainedTable_eval pre check x z
  have left : output ∘ Sum.inl = pre.eval x ∘ Sum.inl := congrArg (· ∘ Sum.inl) actual
  have right : y = check.eval (Sum.elim (pre.eval x) z) := congrArg (· ∘ Sum.inr) actual
  rw [left,right]
  exact ⟨phys,flag,next pub gread⟩

omit [Fintype Data] in
set_option maxHeartbeats 2500000 in
/-- Compile the sparse numeric input, moved site rows and checked dense
successor at a single fixed fan-in. The fixed gate constants precede all
tile levels, row counts, widths, and local port alphabets. -/
theorem backend_frames (hm : 0 < m) (n : ℕ) :
    ∃ C p F s : ℕ, ∀ {P : Type} {bits : P → ℕ} (d lev copies V E seeds w : ℕ), 1 ≤ d → (level : lev+1=d+2*n) →
      ∀ (Data : Type) [Fintype Data] (field : FieldBit (↥S) (Cube D) (lev+2*n+1) → Data)
        (seed : ((Cube D → Deck (d+2*n)) × B.Bin) ≃ Fin seeds),
        seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        ∃ f : Frame (Shared B Data d n copies V E w ⊕ Words (Seed B lev) e.count w) (Result B e d n copies V E seeds w),
          (∀ l, d+1 ≤ l → Nat.clog 2 (seeds+copies*E) + (Nat.clog 2 (Fintype.card B.Bin)+keyWidth (Fintype.card (Cube D)) (d+2*n)) + w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ (1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card B.Bin)*(2*Fintype.card B.Bin+1)+1) +
              seeds*((sitePattern (n := n) B).bins+90*Fintype.card (Cube D)*(d+2*n+1)) +
              (copies*V+copies*E+seeds+1)*F*l^s) ∧ BackendReads B e P bits level field seed f := by
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames B e hm n
  refine ⟨C,p,F,s,?_⟩
  intro P bits d lev copies V E seeds w hd level Data instData field seed hn hs he
  obtain ⟨_,f,_,_,cost,reads⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hd level Data field seed hn hs he
  refine ⟨f.select Sum.inr,by simpa only [Frame.select_size] using cost,?_⟩
  intro child site row dummy occ oldRaw cls L ω old slot hole physical nextHole en pick shift x present ready read
    bound total room g hold hchart hproj stage z y
  have projected : y = f.eval (Sum.elim x z) ∘ Sum.inr := funext fun j => Frame.select_eval ..
  rw [projected]
  exact (reads child site row dummy occ oldRaw cls L ω present ready read bound total room g hold hchart hproj z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end
