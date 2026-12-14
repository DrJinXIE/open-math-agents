-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0362
import OAI.Fused.B0379
import OAI.Computability.BorderVNP.PackedInheritedRoundValue
import OAI.Fused.B0349x1
import OAI.Fused.B0365
import OAI.Fused.B0153x2
import OAI.Fused.B0345
import OAI.Fused.B0376x0
import OAI.Fused.B0256
import OAI.Fused.B0374x1
import OAI.Fused.B0380x0
import OAI.Fused.B0270x6

-- SOURCE OAI.Computability.BorderVNP.ShortenCalibratedPhysicalWidth
section
/-!
# Compiled physical sample traces at an externally supplied word width

Predecessor and successor records can share one public word width across
the full epoch. Every width that accommodates the count bank and scores
yields the calibrated physical trace, with explicit gate costs at that width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The actual cable histogram and the same selector that realizes the calibrated
constant compose with one tile-volume factor per child. The physical trace
decodes the bits of this composite on each admissible classified input. -/
theorem classifiedTraceAtWidth_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P A p C e : ℕ, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0 < d) (_ : 1 ≤ r) (_ : d+1 = r+2*n) (hk : 0 < k)
      {Data : Type*} [Fintype Data] (sites rows nameWidth H w : ℕ) (home : Fin rows → Fin k)
      (field : FieldBit (↥S) (Cube D) (d+1+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w →
      ∃ (table : Frame (Classified Data (↥B.types) sites rows nameWidth w) (B.SelectionTables n (d+1) w k))
        (selector : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k)),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          (selector.subst table).size ≤ 1+(rows+k*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p +
            (1+k*(vol*C*(d+1+w+1)^e))) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          ∀ (slot : (parallelPacks (fun i => (child i).pack)).layout.Edge ↪ Fin rows) (_ : ∀ a, home (slot a) = a.1)
            (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
            PhysicalReads B (factorEnum D) (by omega) field (fun i => (child i).pack) (fun i => (child i).active)
              (childSites child) L slot x →
            (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
            B.PhysicalTrace child L selector (table.eval x) hk N ∧
              (selector.subst table).eval x = selector.eval (table.eval x) := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B (factorEnum D) (candidateEnum D n)
  obtain ⟨P,C,e,hP,make⟩ := compiled
  refine ⟨P,A,p,C,e,hP,?_⟩
  intro d r k hd hr level hk Data instData sites rows nameWidth H w home field vol den hH width
  obtain ⟨table,hs,reads⟩ := tables r (d+1) hr level w k sites rows nameWidth home field
  obtain ⟨selector,ht,run⟩ := make d k w hd hk den
  refine ⟨table,selector,?_,?_⟩
  · intro T hrows hw
    rw [Frame.subst_size]
    exact Nat.add_le_add (hs T hrows hw) ht
  · intro Port bits K child L midpoint slot owner x input cap
    obtain ⟨hz,hcount⟩ := reads (fun i => (child i).pack) (fun i => (child i).active) (childSites child)
      L slot owner x input H hH cap
    exact ⟨run child L midpoint (table.eval x) H hz hcount width,funext (Frame.subst_eval selector table x)⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPackFrontRead
section
/-! # Reading the calibrated child geometry from its merged public cable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n d k V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {Data : Type*} [Fintype Data] {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))

/-- A segment reader applied to the saved parallel layout produces a single
set of labels for the actual positive child cables at the motion domain.
Transporting the level changes neither cable charge nor measured distance. -/
theorem frontChildRead (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V)
    (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    (raw : Raw Data (k*V) (k*E) w w → Bool)
    (ready : SegmentReady S (parallelPacks fun i => (child i).pack).layout (parallelName sites)
      (parallelName rows) (parallelDummy dummy) (fun v => (child v.1).site v.2) field
      (fun a => (child a.1).charged a.2) raw)
    (short : ∀ i a, (child i).charged a = true →
      dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h)
    (reader : Frame (Raw Data (k*V) (k*E) w w) (Classified Data (↥B.types) (k*V) (k*E) w w))
    (recovers : Reconstructs.{_,u} B (factorEnum D) (by omega)
      (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field) reader) :
    ∃ L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child),
      PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
        (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L (parallelName rows) (reader.eval raw) := by
  let level := Nat.add_right_comm d (2*n) 1
  obtain ⟨valid,fieldRead⟩ := ready.fields_atLevel level
  have hdist (i a) (ha : (child i).charged a = true) :
      dist (childSites child i ((child i).pack.layout.src a)) (childSites child i ((child i).pack.layout.dst a)) ≤ 2*h := by
    rw [childSites,childSites,levelCast_dist]
    exact short i a ha
  have out := recovers (fun i => (child i).pack) (childSites child) (fun i v => valid ⟨i,v⟩)
    (fun i => (child i).charged) (parallelName sites) (parallelName rows) (parallelDummy dummy)
    raw ready.names fieldRead ready.charge hdist
  rw [positiveMask_childSites child] at out
  exact out

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedFront
section
/-!
# Selecting one complete geometric pack motion from the predecessor records

Occupied child tables enter separately. The circuit merges their pointers,
classifies the physical rows, evaluates all exact candidate histograms and
decodes the selected forward translations. It retains the merged table and
the classification for the site mover and the cut-directory serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.Frame Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open Hecke PackMotions Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Uniform coefficients for row reconstruction, candidate histograms,
exact selection and the forward quaternion correction. -/
structure FrontCosts where
  /-- Shared per-row reconstruction coefficient. -/
  reader : ℕ
  /-- Degree of the reconstruction depth bound. -/
  readerDegree : ℕ
  /-- Coefficient for the candidate histogram circuits. -/
  histogram : ℕ
  /-- Degree of the histogram word-size bound. -/
  histogramDegree : ℕ
  /-- Coefficient for the complete pack selector. -/
  selector : ℕ
  /-- Degree of the selector depth and word-size bound. -/
  selectorDegree : ℕ
  /-- Coefficient for the pullback-to-forward motion correction. -/
  inverse : ℕ
  /-- Degree of the inverse address calculation. -/
  inverseDegree : ℕ

/-- Gate budget on one node with original and merged tables. The two physical
volumes below count sites/cables in the merged layout and product-cover tiles. -/
def FrontCosts.bound (a : FrontCosts) (k V E w data kinds q l n vol T : ℕ) :=
  let rows := k*E
  let sites := k*V
  let merge := 1+rows*600*(w+1)^2
  let reader := 300*(sites+2*rows+1)*(Nat.clog 2 (sites+2*rows)+w+data+1)^3 +
    (1+rows*(a.reader*(l+2*n+1)^a.readerDegree+2*kinds+3))
  let hist := 1+(rows+k*(vol+1))*a.histogram*(Nat.clog 2 (T+vol+2)+1)^a.histogramDegree
  let select := 1+k*(vol*a.selector*(l+w+1)^a.selectorDegree)
  let inverse := 1+k*(1+q*a.inverse*(l+1)^a.inverseDegree)
  merge+(reader+((hist+select)+inverse))

/-- Wires used to identify the selector's exact finite pre-motion candidate. -/
noncomputable abbrev FrontCandidate (D n : ℕ) :=
  Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n))

private def forwardAt {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : Frame X (Motion M q b k) := level ▸ f

private theorem forwardAt_size {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : (forwardAt level f).size = f.size := by cases level; rfl

private theorem forwardAt_eval {X M : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    {q a b k : ℕ} (enum : Fin q ≃ Cube D) (level : a=b) (f : Frame X (Motion M q a k)) (x : X → Bool)
    (pick : Fin k → M) (shift : Fin k → Cube D → Deck a) (he : f.eval x = motionWires enum pick shift) :
    (forwardAt level f).eval x = motionWires enum pick (fun i j => deckCast level (shift i j)) := by
  cases level
  exact he

/-- The actual saved public rows, common recovered labels, and decoded
geometric sample witnessed by a front-end circuit's outputs. -/
def SelectedFrontReads {d r k V E w : ℕ} (level : d+1=r+2*n) (hk : 0<k)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (y : Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w → Bool) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  ∃ (occ : Fin (k*E) → Bool) (raw : Raw Data (k*V) (k*E) w w → Bool)
    (cls : Classified Data (↥B.types) (k*V) (k*E) w w → Bool)
    (L : Labels B input (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
    (∀ j, occ j = true ↔ j ∈ Set.range (parallelName rows)) ∧
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => (child v.1).site v.2) field (fun a => (child a.1).charged a.2) raw ∧
    PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
      input (fun i => (child i).active) (childSites child) L (parallelName rows) cls ∧
    B.SampleDeviation child L ω hk N ∧
    y = Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires (factorEnum D) (fun i => sampledChoice (candidateEnum D n) (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) cls)

/-- A complete selected physical front end for a node of the public combining
tree. All cutoffs and cost coefficients precede the depth, fan-in, table shape
and valuation. Every real cable and the same selected geometric motion feed
both the successor site table and the cut-directory stage. -/
theorem selectedFront_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P cut : ℕ, ∃ cost : FrontCosts, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0<d) (_ : 1≤r) (level : d+1=r+2*n)
      (hk : 0<k) (_ : cut ≤ d+1+2*n) {Data : Type*} [Fintype Data] (V E H w : ℕ)
      (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w → k*V ≤ 2^w →
      ∃ f : Frame (Fin k × (Fin E ⊕ Raw Data V E w w))
        (Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w),
        (∀ T, k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ cost.bound k V E w (Fintype.card Data) (Fintype.card B.types) (Fintype.card (Cube D)) (d+1) n vol T) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
          (dummy : ∀ i, Fin E → (child i).pack.layout.Site) (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
          (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (rows i)) →
          (∀ i, SegmentReady S (child i).pack.layout (sites i) (rows i) (dummy i) (child i).site field
            (child i).charged (fun j => x (i,.inr j))) →
          (∀ i a, (child i).charged a = true →
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h) →
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
          SelectedFrontReads B level hk field child sites rows dummy (f.eval x) N := by
  obtain ⟨cut,R,t,reconstruct⟩ := reconstruct_frames B (factorEnum D)
  obtain ⟨P,A,p,C,e,hP,select⟩ := classifiedTraceAtWidth_frames B compiled
  obtain ⟨F,b,forward⟩ := traceMotion_frames
  let cost : FrontCosts := ⟨R,t,A,p,C,e,F,b⟩
  refine ⟨P,cut,cost,hP,?_⟩
  intro d r k hd hr level hk hc Data instData V E H w field vol den room fits hV
  let deep := fieldAtLevel (Nat.add_right_comm d (2*n) 1) field
  let home := fun j : Fin (k*E) => (finProdFinEquiv.symm j).1
  obtain ⟨merge,hm,hmerge⟩ := merge_frames Data k V E w
  obtain ⟨reader,hrd,read⟩ := reconstruct (d+1+2*n) (by omega) hc Data (k*V) (k*E) w w hV deep
  obtain ⟨table,selector,hsel,run⟩ := select d r k hd hr level hk (k*V) (k*E) w H w home deep den room fits
  obtain ⟨inverse,hinv,inv⟩ := forward (factorEnum D) B.Bin (d+1) _ w k
  let choose := selector.subst table
  let move := forwardAt level (inverse.subst choose)
  let f := frontWires (occupiedMerge merge) reader move
  refine ⟨f,?_,?_⟩
  · intro T he hw
    simp only [f,frontWires_size,occupiedMerge_size,move,forwardAt_size,Frame.subst_size]
    exact Nat.add_le_add hm (Nat.add_le_add hrd (Nat.add_le_add (hsel T he hw) hinv))
  · intro Port bits K child sites rows dummy x occupied children short midpoint cap
    let saved := (occupiedMerge merge).eval x
    let occ := saved ∘ Sum.inl
    let raw := saved ∘ Sum.inr
    have hraw : raw = merge.eval (fun z => x (z.1,.inr z.2)) := occupiedMerge_raw merge x
    have ready := merge_ready (fun i => (child i).pack) sites rows dummy (fun i => (child i).site)
      field (fun i => (child i).charged) (fun i j => x (i,.inr j)) children hV hmerge
    rw [← hraw] at ready
    obtain ⟨L,physical⟩ := frontChildRead B child sites rows dummy field raw ready short reader read
    let cls := reader.eval raw
    obtain ⟨⟨pick,pull,flags,keys,_,dev⟩,wire⟩ := run child L midpoint (parallelName rows)
      (parallelName_owner rows) cls physical cap
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (pick i,pull i)
    have output : (inverse.subst choose).eval cls =
        motionWires (factorEnum D) pick (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) := by
      rw [funext (Frame.subst_eval inverse choose cls),wire]
      exact inv _ pick pull flags keys
    have moved := forwardAt_eval (factorEnum D) level (inverse.subst choose) cls pick
      (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) output
    rw [← deckSample_motionWires (factorEnum D) (candidateEnum D n) level pick pull] at moved
    refine ⟨occ,raw,cls,L,ω,occupiedMerge_occupied merge x rows occupied,ready,physical,dev,?_⟩
    have savedBits : saved = Sum.elim occ raw := funext fun j => by cases j <;> rfl
    apply (frontWires_eval (occupiedMerge merge) reader move x).trans
    rw [← savedBits]
    exact congrArg (fun z => Sum.elim saved (Sum.elim z cls)) moved

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedFrontCost
section
/-!
# Descriptor-linear gate cost of the complete physical selection circuit

At positive cover depth the input payload, field width and sort-key width
are polynomial in the logarithm of the expanded size and tile count. The
merged rows and the tile histograms enter only through a single linear factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative.FrontCosts

private theorem lane_term {X R Y W e p : ℕ} (a : ℕ) (hx : X ≤ R) (hy : Y ≤ W) (hW : 1 ≤ W) (hp : p ≤ e) :
    X*a*Y^p ≤ (R*W^e)*a := by
  calc
    _ ≤ R*a*W^e := Nat.mul_le_mul (Nat.mul_le_mul_right a hx)
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hW hp))
    _ = _ := by ac_rfl

private theorem bound_width (a : FrontCosts) (k V E w data kinds q l n vol T W : ℕ)
    (hw : w+1 ≤ W) (hs : Nat.clog 2 (k*V+2*(k*E))+w+data+1 ≤ W)
    (hr : l+2*n+1 ≤ W) (ht : Nat.clog 2 (T+vol+2)+1 ≤ W) (hsel : l+w+1 ≤ W) :
    let R := k*V+2*(k*E)+k*(vol+1)+1
    let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
    a.bound k V E w data kinds q l n vol T ≤
      (R*W^e)*(909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse) := by
  intro R e
  let U := R*W^e
  have he : 1 ≤ W := by omega
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hrow : k*E ≤ R := by dsimp [R]; omega
  have hsite : k*V+2*(k*E)+1 ≤ R := by dsimp [R]; omega
  have hh : k*E+k*(vol+1) ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hv : k*vol ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have c₂ := lane_term 600 hrow hw he (show 2 ≤ e by dsimp [e]; omega)
  have c₃ := lane_term 300 hsite hs he (show 3 ≤ e by dsimp [e]; omega)
  have cR := lane_term a.reader hrow hr he (show a.readerDegree ≤ e by dsimp [e]; omega)
  have cH := lane_term a.histogram hh ht he (show a.histogramDegree ≤ e by dsimp [e]; omega)
  have cS := lane_term a.selector hv hsel he (show a.selectorDegree ≤ e by dsimp [e]; omega)
  have cI := lane_term (q*a.inverse) hk ((by omega : l+1 ≤ l+2*n+1).trans hr) he
    (show a.inverseDegree ≤ e by dsimp [e]; omega)
  have cK := Nat.mul_le_mul_right (2*kinds+3) (hrow.trans hU)
  have h1 := hR.trans hU
  have hfan := hk.trans hU
  change a.bound k V E w data kinds q l n vol T ≤ U*_
  dsimp only [bound]
  change _ ≤ U*_ at c₂ c₃ cR cH cS cI cK
  nlinarith only [c₂,c₃,cR,cH,cS,cI,cK,h1,hfan]

/-- One copy of each merged site/cable and one tile-volume per child,
multiplied by a polynomial in the bit length of the expanded size. The
coefficients precede the tree fan-in, cover depth and row capacities. -/
theorem bound_le (a : FrontCosts) (kinds q n G g : ℕ) :
    ∃ A p : ℕ, ∀ (k V E w data l vol T : ℕ), k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
      l ≤ Nat.clog 2 vol+2 → data ≤ G*(l+2*n+1)^g →
      a.bound k V E w data kinds q l n vol T ≤
        (k*V+2*(k*E)+k*(vol+1)+1)*A*(Nat.clog 2 (T+vol+2)+1)^p := by
  let M := G*(3+2*n)^g+2*n+8
  let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
  let C := 909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse
  refine ⟨M^e*C,(g+1)*e,?_⟩
  intro k V E w data l vol T sites rows width depth payload
  let L := Nat.clog 2 (T+vol+2)+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have power : L ≤ L^(g+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (by omega : 1 ≤ g+1)
  have hword : w ≤ L := width.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hsort : Nat.clog 2 (k*V+2*(k*E)) ≤ L+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have padded : k*V+2*(k*E) ≤ (T+vol+2)*2^2 := by omega
    exact padded.trans (Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide) (T+vol+2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  have logvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdep : l ≤ 3*L := by dsimp [L]; omega
  have hn := Nat.le_mul_of_pos_right (2*n) hL
  have hdeep : l+2*n+1 ≤ (3+2*n)*L := by
    dsimp [L] at hL hdep hn ⊢
    rw [Nat.add_mul]
    omega
  have hd : data ≤ (G*(3+2*n)^g)*L^(g+1) := calc
    _ ≤ G*((3+2*n)*L)^g := payload.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeep _))
    _ = (G*(3+2*n)^g)*L^g := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_succ _))
  let W := M*L^(g+1)
  have hW : (G*(3+2*n)^g)*L^(g+1) + 2*n*L^(g+1) + 8*L^(g+1) = W := by simp [W,M,Nat.add_mul]
  have hn' := Nat.le_mul_of_pos_right (2*n) (hL.trans power)
  have h := bound_width a k V E w data kinds q l n vol T W (by omega) (by omega)
    (by omega) (by change L ≤ W; omega) (by omega)
  refine h.trans_eq ?_
  change (_*(M*L^(g+1))^e)*C = _*(M^e*C)*L^((g+1)*e)
  rw [mul_pow,← pow_mul]
  ring

end Shortening.PublicRelative.FrontCosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedObservationFiber
section
/-! # Exact fibers of inherited sparse observations

The interval rows stage the prior incident words uniquely for each old private
guess. This gives a bijection of accepting guesses for every fixed list of
observed entries, without specializing any scalar in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The private guesses at a fixed site input that produce the specified complete
sequence of observed signs and gadget identifiers. -/
abbrev Site.Fiber (s : Site) (input : Fin s.incoming → Bool) (obs : List (Bool × Option ℕ)) :=
  {g : Fin s.work → Bool // s.observe (bits g input) = some obs}

variable (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Append the forced former cable and port words to each old successful guess. -/
def extendFiber (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))
    (g : s.Fiber (input ∘ read) obs) : (s.retain n cuts).Fiber input obs :=
  ⟨Fin.append g.val (input ∘ read),by
    exact (observe_layer s loc cuts read cover g.val (input ∘ read) input).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Retention gives a bijection on each individual observation fiber. Every valid
new guess arises by appending exactly the forced input to its unique old work prefix. -/
noncomputable def retainFiberEquiv (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ)) : s.Fiber (input ∘ read) obs ≃ (s.retain n cuts).Fiber input obs := by
  apply Equiv.ofBijective (extendFiber s loc cuts read cover input obs)
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have h := congrArg (fun u : (s.retain n cuts).Fiber input obs => u.val (i.castAdd s.incoming)) he
    exact (Fin.append_left x.val (input ∘ read) i).symm.trans (h.trans (Fin.append_left y.val (input ∘ read) i))
  · intro u
    obtain ⟨⟨g,old⟩,h⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
    change Fin.append g old = u.val at h
    have hu := (observe_layer s loc cuts read cover g old input).symm.trans
      ((congrArg (fun w : Fin (s.work+s.incoming) → Bool => (s.retain n cuts).observe (bits w input)) h).trans u.property)
    by_cases ho : old = input ∘ read
    · subst old
      rw [ite_eq_left rfl] at hu
      exact ⟨⟨g,hu⟩,Subtype.ext h⟩
    · rw [ite_eq_right ho] at hu
      contradiction

/-- The bijection preserves every original guessed bit at its original index. -/
theorem retainFiber_prefix (g : s.Fiber (input ∘ read) obs) (i : Fin s.work) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.castAdd s.incoming) = g.val i :=
  Fin.append_left g.val _ i

/-- Its appended suffix is the forced input, including lanes at either kind of cut hook. -/
theorem retainFiber_suffix (g : s.Fiber (input ∘ read) obs) (i : Fin s.incoming) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.natAdd s.work) = input (read i) :=
  Fin.append_right g.val _ i

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)
    (hs : s.incoming = incoming p.layout v)
    (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

/-- Observation fibers of the concrete sewn site are equivalent to the former site's
fibers on the physically reconstructed whole cable and port words. -/
noncomputable def retainedObservationFiber (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local) :
    s.Fiber (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) obs ≃
    (retained e p bin perm name positive first q v oldID nextID portID s).Fiber
      (successorInput e p bin perm positive first q v nextID portID y x) obs := by
  let new := successorInput e p bin perm positive first q v nextID portID y x
  let projection := layerRead e p bin perm positive first q v oldID nextID portID ∘ Fin.cast hs
  have h : new ∘ projection = (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) := by
    funext k
    exact congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k)
  rw [← h]
  exact retainFiberEquiv s loc _ projection ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs) new obs

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedSewingFiber
section
/-! # Complete observation fibers of the sparse zero-or-copy exterior sewing stage

The physical interval tests set absent old lanes to false and copy every live old
lane from its true sewn input. The same old independent choices occur once in
each successful observation fiber, at exactly their original addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited
open scoped Classical

variable (s : Site) (loc : s.Local) {n : ℕ} (read : Fin s.incoming → Option (Fin n))
    (x : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Original input reconstructed from the current sparse cable and free-port words. -/
def oldInput (i : Fin s.incoming) : Bool := (read i).elim false x

/-- Write the old work and its uniquely restored old incidence array. -/
def extendObservation (g : s.Fiber (oldInput s read x) obs) :
    (stage s n (intervals read)).Fiber x obs :=
  ⟨Fin.append g.val (oldInput s read x),by
    exact (stage_observe_bits s loc _ read (intervals_cover read) g.val (oldInput s read x) x).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Invert the complete physical stage tape on the exact list of observed signs and
IDs. The absent lanes have a single legal zero filling. -/
noncomputable def stageFiberEquiv :
    s.Fiber (oldInput s read x) obs ≃ (stage s n (intervals read)).Fiber x obs :=
  Equiv.ofBijective (extendObservation s loc read x obs) <| by
    constructor
    · intro a b eq
      apply Subtype.ext
      funext i
      have h := congrArg (fun u : (stage s n (intervals read)).Fiber x obs => u.val (i.castAdd s.incoming)) eq
      exact (Fin.append_left a.val _ i).symm.trans (h.trans (Fin.append_left b.val _ i))
    · intro u
      obtain ⟨⟨g,o⟩,he⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
      change Fin.append g o = u.val at he
      have hu := (stage_observe_bits s loc (intervals read) read (intervals_cover read) g o x).symm.trans
        ((congrArg (fun w => (stage s n (intervals read)).observe (bits w x)) he).trans u.property)
      by_cases hh : o = oldInput s read x
      · subst o
        have pass : s.observe (bits g (oldInput s read x)) = some obs :=
          (ite_eq_left (show oldInput s read x = (fun k => (read k).elim false x) from rfl)).symm.trans hu
        exact ⟨⟨g,pass⟩,Subtype.ext he⟩
      · have hn : o ≠ fun k => (read k).elim false x := hh
        have bad : (none : Option (List (Bool × Option ℕ))) = some obs := (ite_eq_right hn).symm.trans hu
        contradiction

/-- The fiber map acts on actual private bits by appending the restored incidence array. -/
theorem stageFiberEquiv_val (g : s.Fiber (oldInput s read x) obs) :
    (stageFiberEquiv s loc read x obs g).val = Fin.append g.val (oldInput s read x) := rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedWork
section
/-! # Private choices through successive retained site programs

Each cut appends the old incidence array to the private work. Along an arbitrary
sequence of cuts the original choices keep their numerical addresses, and every
complete list of observed signs and entries has the same fiber at its birth site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The successive installed interval programs on the route of an old site. -/
inductive Site.Retention : Site → Site → Type
  | refl (s : Site) : Site.Retention s s
  | layer {a s : Site} (prev : Site.Retention a s) {n : ℕ}
      (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read) :
      Site.Retention a (s.retain n cuts)
  | forced {a s : Site} (prev : Site.Retention a s) {n : ℕ} (read : Fin s.incoming → Option (Fin n)) :
      Site.Retention a (SewnField.stage s n (SewnField.intervals read))

namespace Site.Retention

variable {a s t : Site}

/-- Join a history of prior cuts to the cuts of the next epoch. -/
def trans (p : a.Retention s) : {t : Site} → s.Retention t → a.Retention t
  | _, .refl _ => p
  | _, .layer q cuts read cover => .layer (p.trans q) cuts read cover
  | _, .forced q read => .forced (p.trans q) read

/-- Read the original incidence lanes from the actual terminal input. -/
def readInput : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.incoming → Bool)
  | _, .refl _, x => x
  | _, .layer p _ read _, x => p.readInput (x ∘ read)
  | _, .forced p read, x => p.readInput (SewnField.oldInput _ read x)

/-- Write precisely the forced incidence suffix for each successive cut. -/
def complete : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.work → Bool) → (Fin s.work → Bool)
  | _, .refl _, _, g => g
  | _, .layer p _ read _, x, g => Fin.append (p.complete (x ∘ read) g) (x ∘ read)
  | _, .forced p read, x, g =>
    let old := SewnField.oldInput _ read x
    Fin.append (p.complete old g) old

/-- The entire original work area is allocated at every later cut. -/
theorem work_le (p : a.Retention s) : a.work ≤ s.work := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih => exact ih.trans (Nat.le_add_right ..)
  | forced p read ih => exact ih.trans (Nat.le_add_right ..)

/-- Every original private bit, including each independent bottom wire choice,
is still stored at exactly its birth address. -/
theorem complete_prefix (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (j : Fin a.work) :
    p.complete x g (j.castLE p.work_le) = g j := by
  induction p with
  | refl => rfl
  | layer q cuts read cover ih =>
    exact (Fin.append_left (q.complete (x ∘ read) g) (x ∘ read) (j.castLE q.work_le)).trans (ih _)
  | forced q read ih =>
    let old := SewnField.oldInput _ read x
    exact (Fin.append_left (q.complete old g) old (j.castLE q.work_le)).trans (ih _)

/-- The inherited program remains local on its whole allocated bank. -/
theorem locality (p : a.Retention s) (loc : a.Local) : s.Local := by
  induction p with
  | refl => exact loc
  | layer p cuts read cover ih => exact Site.local_retain _ ih cuts read cover
  | forced p read ih => exact SewnField.stage_local _ ih _ read (SewnField.intervals_cover read)

/-- Complete observation fibers along a history of genuine physical interval tests. -/
noncomputable def fiberEquiv : {s : Site} → (p : a.Retention s) → (loc : a.Local) → (x : Fin s.incoming → Bool) →
    (obs : List (Bool × Option ℕ)) → a.Fiber (p.readInput x) obs ≃ s.Fiber x obs
  | _, .refl _, _, _, _ => Equiv.refl _
  | _, .layer q cuts read cover, loc, x, obs => (q.fiberEquiv loc (x ∘ read) obs).trans
      (retainFiberEquiv _ (q.locality loc) cuts read cover x obs)
  | _, .forced q read, loc, x, obs => (q.fiberEquiv loc (SewnField.oldInput _ read x) obs).trans
      (SewnField.stageFiberEquiv _ (q.locality loc) read x obs)

/-- The fiber equivalence acts on the actual physical tape by suffix installation. -/
theorem fiberEquiv_val (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (g : a.Fiber (p.readInput x) obs) :
    (p.fiberEquiv loc x obs g).val = p.complete x g.val := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih =>
    exact congrArg (fun f => Fin.append f (x ∘ read)) (ih _ _)
  | forced p read ih =>
    exact congrArg (fun f => Fin.append f (SewnField.oldInput _ read x)) (ih _ _)

/-- An arbitrary accepted terminal tape contains the unique completion of its birth
private work, even when multiple birth assignments give the same observations. -/
theorem observe_iff (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (raw : Fin s.work → Bool) :
    s.observe (bits raw x) = some obs ↔
      ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw := by
  constructor
  · intro h
    let u : s.Fiber x obs := ⟨raw,h⟩
    let v := (p.fiberEquiv loc x obs).symm u
    exact ⟨v.val,v.property,(p.fiberEquiv_val loc x obs v).symm.trans
      (congrArg Subtype.val ((p.fiberEquiv loc x obs).apply_symm_apply u))⟩
  · rintro ⟨g,h,rfl⟩
    let v : a.Fiber (p.readInput x) obs := ⟨g,h⟩
    exact (congrArg (fun z => s.observe (bits z x)) (p.fiberEquiv_val loc x obs v).symm).trans
      (p.fiberEquiv loc x obs v).property

end Site.Retention

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (edgeID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "cut" => Layer.orderedCuts p edgeID portID v e bin perm binName positive first q nextID

/-- Append the actual stable-order interval program of a selected physical sewing step. -/
noncomputable def orderedRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming p.layout v) :
    birth.Retention (s.retain (incoming (output e p bin perm positive first q).layout (.inl v)) cut) :=
  .layer past cut (layerRead e p bin perm positive first q v edgeID nextID portID ∘ Fin.cast size)
    ((Layer.ordered_covers p edgeID portID v e bin perm binName positive first q nextID).castOld size)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSiteTagRead
section
/-! # Pointwise sparse observations of a tagged site, with its original choices fixed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site

open Diagonal.CellEntries
open scoped Classical

variable {Param Gadget : Type*}

/-- The actual observation fiber for one fixed input and the original
private choices belonging to this site. A successful occurrence of a zero
field scalar remains a passing tag with its true matrix identifier. -/
structure TagRead (site : Site) (input : Fin site.incoming → Bool)
    (compatible : (Fin site.work → Bool) → Prop) (tag : Entry Param Gadget) (number : Gadget ↪ ℕ) where
  /-- Canonical original choices followed by all forced staging bits. -/
  work : Fin site.work → Bool
  /-- Actual ordered observations of the sparse private program. -/
  observations : List (Bool × Option ℕ)
  /-- The selected work contains the prescribed independent private choices. -/
  chosen : compatible work
  /-- Passing is exactly this work vector and the nonzero tagged entry. -/
  read : ∀ g os, compatible g → (site.observe (bits g input) = some os ↔
    tag ≠ 0 ∧ g = work ∧ os = observations)
  /-- Native scalar-ID counts agree at every position, before specialization. -/
  count : tag ≠ 0 → ∀ g, (observations.filterMap Prod.snd).count (number g) = (counters tag).2 g

variable {site current : Site} {tag : Entry Param Gadget} {number : Gadget ↪ ℕ}
    {compatible : (Fin site.work → Bool) → Prop}

/-- Compare original private choices in the offset-zero birth region of
a retained site. -/
def Retention.original (r : site.Retention current) (w : Fin current.work → Bool) : Fin site.work → Bool :=
  fun i => w (i.castLE r.work_le)

/-- Appending the actual forced inputs preserves the complete tagged
observation fiber, including its order and each selected scalar count. -/
def TagRead.retained (r : site.Retention current) (loc : site.Local) (input : Fin current.incoming → Bool)
    (h : TagRead site (r.readInput input) compatible tag number) :
    TagRead current input (fun g => compatible (r.original g)) tag number where
  work := r.complete input h.work
  observations := h.observations
  chosen := by
    have old : r.original (r.complete input h.work) = h.work :=
      funext fun j => r.complete_prefix input h.work j
    exact old.symm ▸ h.chosen
  read g os hg := by
    rw [r.observe_iff loc input os g]
    constructor
    · rintro ⟨v,seen,hv⟩
      have old : r.original g = v := by
        rw [←hv]
        exact funext fun j => r.complete_prefix input v j
      obtain ⟨pass,eq,report⟩ := (h.read v os (old ▸ hg)).mp seen
      exact ⟨pass,hv.symm.trans (congrArg (r.complete input) eq),report⟩
    · rintro ⟨pass,rfl,rfl⟩
      exact ⟨h.work,(h.read _ _ h.chosen).mpr ⟨pass,rfl,rfl⟩,rfl⟩
  count := h.count

/-- A passing prescribed birth tag has exactly one compatible successful
work vector, even if many other independent bottom witnesses pass. -/
theorem TagRead.unique {input : Fin site.incoming → Bool} (h : TagRead site input compatible tag number)
    (passed : tag ≠ 0) : ∃! g, compatible g ∧ ∃ os, site.observe (bits g input) = some os := by
  refine ⟨h.work,⟨h.chosen,h.observations,(h.read _ _ h.chosen).mpr ⟨passed,rfl,rfl⟩⟩,?_⟩
  rintro g ⟨hg,os,seen⟩
  exact ((h.read g os hg).mp seen).2.1

end Packing.Inherited.Site

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSupplementGeometry
section
/-! # Supplemental use-record endpoints in the actual retained cell slabs

A bottom bundle is retained at an injective final host. Its initial copy-major
work prefix fits inside that host's present work. Thus its report endpoints
stay in the canonical private-wire bank, and the combined expanded use widths
of an owned cell are charged once to distinct retained site slabs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Inherited CellAddresses
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (M : Network D P bits) (cell : M.Site → ℕ) (program : M.Site → Site)
variable {s : ℕ} (siteID : M.Site ↪ Fin s) (host : J ↪ M.Site)
variable (bundle : J → Bundle)

/-- A site's final physical slab contains the old box at its original offset zero. -/
def RetainedOperands : Prop :=
  ∀ j, (bundle j).header.boxBase =
      siteBase M cell (cell (host j)) siteID (fun v => (program v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).header.copies*(bundle j).header.stride = birth.work ∧
      Nonempty (birth.Retention (program (host j)))

variable (operands : RetainedOperands M cell program siteID host bundle)

include operands

omit [Fintype P] [Fintype J] in
/-- Each complete bottom box ends inside its final cell's genuine private-wire part,
after transport through an arbitrary sequence of actual retention layers. -/
theorem retained_box_end (j : J) :
    (bundle j).header.boxBase+(bundle j).header.copies*(bundle j).header.stride ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  obtain ⟨base,birth,work,⟨retention⟩⟩ := operands j
  have old := retention.work_le
  have small : birth.work ≤ (program (host j)).size :=
    old.trans (Nat.le_add_right _ _)
  rw [base,work]
  exact (Nat.add_le_add_left small _).trans (siteBase_fits M cell _ siteID _ ⟨host j,rfl⟩)

omit [Fintype P] [Fintype J] in
/-- Every scalar address emitted for a staged report or the zero suffix fits the
private-wire bound, including the endpoint of an empty suffix. -/
theorem retained_report_scalar (j : J) (rank : ℕ) (hr : rank ≤ (bundle j).header.cap)
    (stride : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (copies : 0 < (bundle j).header.copies) :
    (bundle j).header.boxBase+(bundle j).header.orig+rank ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  have one := Nat.mul_le_mul_right (bundle j).header.stride copies
  rw [Nat.one_mul] at one
  have h : (bundle j).header.orig+rank ≤ (bundle j).header.stride := by
    rw [stride]
    exact Nat.add_le_add_left hr _
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (h.trans one) _).trans (retained_box_end M cell program siteID host bundle operands j)

/-- The exact owner sublist in its native stable order, indexed by its original name. -/
abbrev Owned (c : ℕ) := {j : J // cell (host j) = c}

/-- Inject an owned original into the real final cell's own site directory. -/
def ownerSite (c : ℕ) : Owned M cell host c ↪ {v : M.Site // cell v = c} where
  toFun j := ⟨host j.val,j.property⟩
  inj' _ _ h := Subtype.ext (host.injective (congrArg Subtype.val h))

omit operands in
private theorem embedding_sum {I U : Type} [Fintype I] [Fintype U] (e : I ↪ U) (f : U → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype P] in
/-- Summing copy-major reservations over all owned origins charges each true retained
site once, and only once, to this cell's actual site-storage budget. -/
theorem owned_work_le (c : ℕ) :
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.stride) ≤
      siteSize M cell c (fun v => (program v).size) := by
  let f := fun v : {v : M.Site // cell v = c} => (program v.val).size
  have one (j : Owned M cell host c) :
      (bundle j.val).header.copies*(bundle j.val).header.stride ≤ f (ownerSite M cell host c j) := by
    obtain ⟨birth,hb,⟨retention⟩⟩ := (operands j.val).2
    rw [hb]
    exact retention.work_le.trans (Nat.le_add_right _ _)
  refine (Finset.sum_le_sum (fun j _ => one j)).trans ?_
  have bound := embedding_sum (ownerSite M cell host c) f
  refine bound.trans_eq ?_
  unfold siteSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

omit [Fintype P] in
/-- Both the actual chosen use-bit stream and every zero suffix fit inside the
expanded initial reservations of the owned true sites. -/
theorem owned_report_le (c : ℕ)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap) :
    (∑ j : Owned M cell host c, (bundle j.val).useBits) ≤
      ∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap ∧
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap) ≤
      siteSize M cell c (fun v => (program v).size) := by
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [Bundle.useBits,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cap j.val)
  · refine (Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left (bundle j.val).header.copies
      ((Nat.le_add_left _ _).trans_eq (stride j.val).symm))).trans
      (owned_work_le M cell program siteID host bundle operands c)

omit [Fintype P] operands in
/-- The number of row-count headers is at most the number of retained fine sites
of the cell even when all their immutable private sidecars are empty. -/
theorem owned_card_le (c : ℕ) :
    Fintype.card (Owned M cell host c) ≤ Fintype.card {v : M.Site // cell v = c} :=
  Fintype.card_le_of_injective (ownerSite M cell host c) (ownerSite M cell host c).injective

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDense
section
/-! # Specializing a full history on the true sorted physical layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k exp : ℕ} [NeZero D] {I P : Type} [Fintype I]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E]


variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view)

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance denseReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Site, cable, external port and assignment bijections of the actual output save. -/
def Saved :=
  ∀ (i : Fin steps) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    Storage ((F.stage i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (save : Saved F)

/-- Apply the allocator in its sorted input order and store its actual output. -/
noncomputable def move :
    Replay.PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q => (save ⟨n,hn⟩ c q).tracked (stageOutput (F.stage ⟨n,hn⟩ c) tags e y hy pos q)

/-- The public sorted program and the independently specialized scalar tables
compute the same expansion on the same public histogram indices. -/
theorem move_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    Replay.PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (move (Team := Team) (Param := Param) (exp := exp) F y hy pos save) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (stage_sum (F.stage i c) tags e y hy pos values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (stageOutput (F.stage i c) tags e y hy pos q) values x).symm)
  exact congrArg (@Fintype.elems ((F.stage i c).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewNormalized
section
/-! # Host retention when sorting the incoming cables before every cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing CellEntries PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D m d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (e : PaidIdentity K D m)

/-- The input sort, cut, and sewn profile keep every old host and port.
The sorted cable order affects which bits are cut but not the attachment
of an external port. -/
noncomputable def normalizedStage (s : Stage m B d' child) (q : s.Index e) :
    Retains (raw child).layout (s.result e q).pack.layout :=
  (Retains.store (Storage.dense (raw child).layout s.slot)).trans
    (⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩ : Retains s.input.layout (s.result e q).pack.layout)

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view) (save : DenseReplay.Saved F)

private noncomputable def savedState (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) := (F.system.layer n).state ((F.system.histories n hn a).term q)

/-- Every prior sort and every actual public histogram in the normalized
history contributes its own real vertex address map. -/
noncomputable def normalizedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (savedState F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => savedState F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => normalizedAncestry n hj.le (a j) (q.1 j)).trans
      ((normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2)))

/-- Flattened original vertex addresses on the actual densely saved
terminal layout of this normalized history. -/
noncomputable def normalizedHosts (a : Fin (k^steps) → A 0)
    (q : (F.system.histories steps le_rfl (leavesEquiv k (A 0) steps a)).Index) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (view steps (savedState F steps le_rfl (leavesEquiv k (A 0) steps a) q)).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans
    (normalizedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
