-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0350a
import OAI.Fused.B0329x1
import OAI.Fused.B0076x4
import OAI.Fused.B0194x2
import OAI.Fused.B0176

-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentBudget
section
/-!
# Sparse work bound for the public endpoint join and geometric reader

Each of the two endpoint requests per cable is paid for once. The normalized
point tag is a fixed catalog field, the quaternion tile words are linear in
the depth, and optional public payloads may add polynomially many address
bits. The gate bound stays linear in the padded site and cable capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog PublicPopulation TeamScales Filter
open scoped Classical

/-- Exact number of wires holding a public catalogued position. -/
theorem card_fieldBit (T I : Type*) [Fintype T] [Fintype I] (l : ℕ) :
    Fintype.card (FieldBit T I l) = Fintype.card T + 90*Fintype.card I*(l+1) := by
  simp [FieldBit,StackFrame.Slots,AddressCircuit.width]
  ring

/-- The endpoint join and tag reader use linear work in the number of stored
rows up to a polynomial in the binary-field widths and congruence depth. -/
theorem readCost_polylog (A a T : ℕ) :
    ∃ C e : ℕ, ∀ V E k l data L : ℕ, 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(l+1)^a+2*T+3)) ≤
        (V+E+1)*C*L^e := by
  refine ⟨600+A+2*T+4,max 3 a,?_⟩
  intro V E k l data L hL hdepth hword
  let N := V+E+1
  let p := max 3 a
  have lanes : V+2*E+1 ≤ 2*N := by dsimp [N]; omega
  have eN : E ≤ N := by dsimp [N]; omega
  have oneN : 1 ≤ N := by dsimp [N]; omega
  have one : 1 ≤ L^p := Nat.one_le_pow _ _ hL
  have hsort := Nat.mul_le_mul (Nat.mul_le_mul_left 300 lanes)
    ((Nat.pow_le_pow_left hword 3).trans (Nat.pow_le_pow_right hL (le_max_left 3 a)))
  have hrow := Nat.mul_le_mul eN (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left hdepth a).trans (Nat.pow_le_pow_right hL (le_max_right 3 a))))
  have hpad : E*(2*T+3) ≤ N*(2*T+3)*L^p :=
    (Nat.mul_le_mul_right _ eN).trans (Nat.le_mul_of_pos_right _ one)
  have hone : 1 ≤ N*L^p := Nat.mul_pos oneN one
  change _ ≤ N*(600+A+2*T+4)*L^p
  nlinarith only [hsort,hrow,hpad,hone]

/-- The moved-row emission and full allocator histogram fit the same linear
row-volume bound as the public join. The sort term includes one query for
each legal tile and each relative bin. -/
theorem histogramCost_polylog (A a C c H b T bins : ℕ) :
    ∃ F e : ℕ, ∀ V E k d deep data tiles key w L : ℕ, 1 ≤ L → deep+1 ≤ L → d+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      let v := E+tiles*bins
      let r := Nat.clog 2 bins
      Nat.clog 2 v+(r+key)+w+1 ≤ L →
      (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(deep+1)^a+2*T+3))) +
        ((1+E*(H*(d+1)^b)) + (1+E*(C*(d+1)^c) +
          (E*r*(2*bins+1)+2*(v+1)*laneCost (Nat.clog 2 v) (r+key) w))) ≤ (V+E+tiles+1)*F*L^e := by
  obtain ⟨F,e,read⟩ := readCost_polylog A a T
  let r := Nat.clog 2 bins
  let p := max (max e 3) (max b c)
  refine ⟨F+2+H+C+r*(2*bins+1)+400*(bins+1),p,?_⟩
  intro V E k d deep data tiles key w L hL hdeep hd hr v _ hw
  let N := V+E+tiles+1
  have en : E ≤ N := by dsimp [N]; omega
  have hbase : V+E+1 ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := by dsimp [N]; omega
  have h1 := Nat.one_le_pow p L hL
  have hOne : 1 ≤ N*L^p := Nat.mul_pos hn h1
  have hpow (u : ℕ) (hu : u ≤ p) := Nat.pow_le_pow_right hL hu
  have hread := (read V E k deep data L hL hdeep hr).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right F hbase) (hpow e (by dsimp [p]; omega)))
  have row (Q u : ℕ) (hu : u ≤ p) : E*(Q*(d+1)^u) ≤ N*Q*L^p := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul en (Nat.mul_le_mul_left Q ((Nat.pow_le_pow_left hd u).trans (hpow u hu)))
  have hH := row H b (by dsimp [p]; omega)
  have hC := row C c (by dsimp [p]; omega)
  have ht : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^p :=
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ en : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))).trans
      (Nat.le_mul_of_pos_right _ h1)
  have vv : v+1 ≤ N*(bins+1) := by dsimp [v,N]; nlinarith
  have lc := (laneCost_le (Nat.clog 2 v) (r+key) w).trans
    (Nat.mul_le_mul_left 200 ((Nat.pow_le_pow_left hw 3).trans (hpow 3 (by dsimp [p]; omega))))
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 vv) lc
  change _ ≤ N*(F+2+H+C+r*(2*bins+1)+400*(bins+1))*L^p
  nlinarith only [hread,hH,hC,ht,hs,hOne]

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- A common threshold and work polynomial apply at every one of a finite
family of stages, even when the catalogs are recursively prepared. -/
theorem finite_reconstruction_cost {J : Type*} [Fintype J] (S : J → Finset (HyperbolicHost (Cube D)))
    (B : ∀ j, PreparedBins D (S j) h η) :
    ∃ cut C e : ℕ, ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w L : ℕ), V ≤ 2^k → 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
      ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
      ∃ g, g.size ≤ (V+E+1)*C*L^e ∧ Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g := by
  choose cut A a g using fun j => reconstruct_frames (B j) enum
  choose C e cost using fun j => readCost_polylog (A j) (a j) (Fintype.card (B j).types)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup C,Finset.univ.sup e,?_⟩
  intro j l hl hcut Data inst V E k w L fit hL hd hw field
  obtain ⟨f,hf,sem⟩ := g j l hl ((Finset.le_sup (Finset.mem_univ j)).trans hcut) Data V E k w fit field
  exact ⟨f,hf.trans ((cost j V E k l (Fintype.card Data) L hL hd hw).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
      (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j))))),sem⟩

/-- The actual circuit fits the public reconstruction exponent over all teams
and epochs, under the sparse row caps and binary field widths. -/
theorem eventually_reconstruction_work {J : Type*} [Fintype J]
    (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
    {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100)
    (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α) (hg : 1 ≤ growth)
    (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data] (V E k w : ℕ),
        V ≤ 2^k → (V+E+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * width n α) →
        l+1 ≤ Z*logWidth r n^u → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ Z*logWidth r n^u →
        ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
          ∃ g, Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g ∧
            (epochs τ n : ℝ)*teams α τ fan n*g.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,C,e,frames⟩ := finite_reconstruction_cost enum S B
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*e)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num),resources (A*C*(Z:ℝ)^e) (by positivity)] with n hlocal htotal
  intro r hr hmax j l hl hcut Data inst V E k w fit hcap hd hw field
  let L := Z*logWidth r n^u
  obtain ⟨f,hs,sem⟩ := frames j l hl hcut Data V E k w L fit (by dsimp [L]; omega) hd hw field
  refine ⟨f,sem,?_⟩
  have hrw := (hlocal r hr hmax).2.1
  simp only [one_mul] at hrw
  have hvol : growth^epochs τ n*(width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hrw.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsz : (f.size : ℝ) ≤ (V+E+1 : ℝ)*C*((Z : ℝ)*(logWidth r n : ℝ)^u)^e := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*C*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^e) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
      gcongr
      exact hsz.trans (by gcongr)
    _ = (A*C*(Z : ℝ)^e)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*e) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (htotal r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentHistogram
section
/-!
# The exact moved histogram from the named geometric network

One public circuit reads the stable source/destination identifiers, recovers
actual shortest oriented types, applies the selected common whole-pack motions,
and returns the integer allocator population at every legal geometric seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n copies V E k w : ℕ} {Data M : Type*} [Fintype Data] [Fintype M] [DecidableEq M]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D) (perm : M → Equiv.Perm (Cube D))
variable (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

private noncomputable def withMotion {l : ℕ}
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) :
    Frame (Motion M q l copies ⊕ Raw Data V E k w)
      (Motion M q l copies ⊕ Classified Data (↥B.types) V E k w) :=
  parallelFrame (Frame.initial Sum.inl) (g.subst (Frame.initial Sum.inr))

omit [DecidableEq M] in
private theorem withMotion_eval {l : ℕ} (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w))
    (b : Motion M q l copies → Bool) (x : Raw Data V E k w → Bool) :
    (withMotion B g).eval (Sum.elim b x) = Sum.elim b (g.eval x) := by
  have get : (Frame.initial (Sum.inr : Raw Data V E k w → Motion M q l copies ⊕ Raw Data V E k w)).eval
      (Sum.elim b x) = x := funext fun _ => by simp
  funext j
  cases j <;> simp [withMotion,Frame.subst_eval,get]

/-- Physical meaning of the live fields, moved bin addresses and bin counts
emitted by a stage. The joint lifts are chosen before the pack motion bank. -/
def HistogramRows {d : ℕ} (hd : 1 ≤ d)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies)
    (f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
      (Classified Data (↥B.types) V E k w ⊕
        ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w)))) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
    (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    (∀ e, home (rows e) = e.1) →
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
      (sites i ((input i).layout.dst e)) ≤ 2*h) →
    let active := positiveMask input sites charged
    ∃ L : Labels B input active sites, ∀ (pick : Fin copies → M)
      (shift : Fin copies → Cube D → Deck (d+2*n)),
      let bin := jointTags B perm word input active sites L pick shift
      let run := f.eval (Sum.elim (motionWires enum pick shift) x)
      PhysicalReads B enum (by omega) field input active sites L rows (run ∘ Sum.inl) ∧
      (∀ cable : Active input active, ∃ v, bin ⟨cable.1,cable.2.val⟩ = some v ∧
        ∀ j, run (.inr (.inl (rows ⟨cable.1,cable.2.val⟩,j))) = PublicMovedBin.binWires B enum v j) ∧
      ((∀ z, SeedIntervals.count (parallelPacks input).layout bin z < 2^w) → ∀ z,
        ParseBatchSort.value (fun j => run (.inr (.inr (z,j)))) =
          SeedIntervals.count (parallelPacks input).layout bin z)

set_option maxHeartbeats 1200000 in
/-- Exact aggregate of selected bins, starting with the two actual endpoint IDs
and the site table rather than precomputed cable labels or bin populations. -/
theorem rawHistogram_frames :
    ∃ cut A a C c H b : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
      ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ) (_ : V ≤ 2^k)
        (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies),
      ∃ f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
        (Classified Data (↥B.types) V E k w ⊕
          ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w))),
        (let v := E + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
           (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
           ((1+E*(H*(d+1)^b))+(1+E*(C*(d+1)^c)+(E*r*(2*Fintype.card B.Bin+1)+
             2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)))) ∧
        HistogramRows B enum perm word hd field home f := by
  obtain ⟨cut,A,a,geom⟩ := reconstruct_frames B enum
  -- A single gate polynomial serves every input wire set and every padded row count.
  obtain ⟨C,c,moves⟩ := joint_frames B enum perm word
  obtain ⟨H,b,placed⟩ := jointRows_frames B enum perm word
  refine ⟨cut,A,a,C,c,H,b,?_⟩
  intro d hd hcut Data inst V E k w copies fit field home
  obtain ⟨g,gs,rg⟩ := geom _ (by omega) hcut Data V E k w fit field
  let pins := jointPins (V := V) (k := k) (w := w) B enum home field (M := M)
  obtain ⟨hist,hs,hm⟩ := moves d hd w copies pins
  obtain ⟨emit,em,he⟩ := placed d hd w copies pins
  let out := parallelFrame (Frame.initial Sum.inr) (parallelFrame emit hist)
  refine ⟨out.subst (withMotion B g),?_,?_⟩
  · simp only [out,Frame.subst_size,withMotion,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add gs (by simpa only [Fintype.card_fin] using Nat.add_le_add em hs)
  · intro P bits K input sites valid charged site rows dummy x owner names data mask short active
    obtain ⟨L,read⟩ := rg input sites valid charged site rows dummy x names data mask short
    refine ⟨L,?_⟩
    intro pick shift bin run
    let y := Sum.elim (motionWires enum pick shift) (g.eval x)
    have reads := jointReads_of_physical B enum home field input active sites L rows owner (g.eval x) hd read pick shift
    have state : run ∘ Sum.inl = g.eval x := by
      funext j
      simp [run,out,Frame.subst_eval,withMotion_eval]
    refine ⟨state.symm ▸ read,?_,?_⟩
    · intro cable
      obtain ⟨v,hv,encoded⟩ := he input active sites L rows pick shift y reads cable
      exact ⟨v,hv,fun j => by
        simpa only [run,Frame.subst_eval,withMotion_eval,out,parallelFrame_eval_inr,parallelFrame_eval_inl,y]
          using encoded j⟩
    · intro fits z
      have histOK := hm input active sites L rows pick shift y reads fits z
      simpa only [run,out,Frame.subst_eval,withMotion_eval,parallelFrame_eval_inr,y] using histOK

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section
/-!
# Public identifier and count widths for stable shortening rectangles

Expanded local records bound the total cable-bit population, including inactive
cables. A single binary word can hold every stable row identifier and every
possible multiplied seed count. The bit length is logarithmic in the processor
parameters throughout the complete public history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- Summed expanded records pay for every bit of every old cable, including
cables which are presently uncharged. -/
theorem totalWidth_le_records {D : ℕ} {P T : Type*} [Fintype P] [Fintype T]
    {bits : P → ℕ} (N : Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ)
    (cap : ℕ) (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap) :
    (∑ e, N.width e) ≤ Fintype.card T * cap := by
  have all := localRecords_near N true prior payload tile Finset.univ
  simp only [Finset.mem_univ] at all
  have widths : (∑ e, N.width e) ≤ localRecords N true prior payload (fun _ => True) := by
    simp only [localRecords,testedWidth,recordCost,↓reduceIte]
    have here := Finset.sum_le_sum (s := Finset.univ) fun e _ => Nat.le_add_left (N.width e) 1
    omega
  exact widths.trans (all.le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hc t))

/-- Word width sufficient for both stable endpoint/edge pointers and the
entire multiplied seed pool. -/
def wordSize (sites edges multiplier tiles expanded : ℕ) :=
  Nat.clog 2 (1+sites+edges+multiplier*(tiles*expanded))

theorem wordSize_fits (sites edges multiplier tiles expanded : ℕ) :
    sites ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      edges ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      multiplier*(tiles*expanded) < 2^wordSize sites edges multiplier tiles expanded := by
  have h := Nat.le_pow_clog (by decide : 1<2) (1+sites+edges+multiplier*(tiles*expanded))
  unfold wordSize
  omega

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

/-- With at most a fixed polynomial in the physical length and team size
worth of bits and names, the chosen word width is an explicit constant
multiple of the paper's ordinary address logarithm. -/
theorem wordSize_le_logWidth {n r sites edges multiplier tiles expanded : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hptr : sites+edges+1 ≤ 2*n*r)
    (htiles : tiles ≤ n*r) (hbits : expanded ≤ n) (hm : multiplier ≤ n) :
    wordSize sites edges multiplier tiles expanded ≤ 3*logWidth r n := by
  let U := 2*n*r
  have tilesU : tiles ≤ U := htiles.trans (by dsimp [U]; nlinarith)
  have hb : multiplier*(tiles*expanded) ≤ n*(U*n) := Nat.mul_le_mul hm (Nat.mul_le_mul tilesU hbits)
  have sup : 1+sites+edges+multiplier*(tiles*expanded) ≤ U^3 := by
    have un : 2*n ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_right _ hr
    have square : n*n + 1 ≤ U*U := by nlinarith [Nat.mul_le_mul un un]
    have use := Nat.mul_le_mul_left U square
    change sites+edges+1 ≤ U at hptr
    nlinarith only [hptr,hb,use]
  rw [public_logWidth]
  apply Nat.clog_le_of_le_pow
  change _ ≤ 2^(3*Nat.clog 2 U)
  rw [mul_comm 3 _,pow_mul]
  exact sup.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) U) 3)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The exact static rectangle cap throughout the history, in the form used
by the sparse compiler. Its multiplier includes the K children of every node. -/
theorem joinedRows_real_bound {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ)
    (seeds : ℕ → ℕ → ℕ) (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ}
    (ht : t<T) (hj : j<rounds) (A : ℝ) (ha : 0 ≤ A) {n r : ℕ}
    (hinit : (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))) {α : ℝ} (hw : 1 ≤ width n α) :
    let old := epochRows e fan rounds extra seeds initial t
    let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
    (rows.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*
      ((epochFactor e fan rounds extra bins : ℝ)^T * width n α) := by
  intro old rows
  have h : (rows.volume V : ℝ) ≤ (epochFactor e fan rounds extra bins : ℝ)^T * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  apply h.trans
  have hW : 1 ≤ (width n α : ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (epochFactor e fan rounds extra bins : ℝ)^T * (A*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
    _ ≤ _ := by
      let vol := A*(r*(n : ℝ)^(9/10 : ℝ))
      let G := (epochFactor e fan rounds extra bins : ℝ)^T
      change G*vol ≤ vol*(G*(width n α : ℝ))
      calc
        G*vol ≤ (G*vol)*(width n α : ℝ) := le_mul_of_one_le_right (by dsimp [G,vol]; positivity) hW
        _ = _ := by ring

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentRoundWork
section
/-!
# Work of the finite sequence of public shortening rounds

The joint congruence threshold and gate polynomial are taken before the
level, the number of copies, and the profile-dependent public arrays. The
number of sites, cables, and tiles is the only linear factor. This includes
both the allocator's actual integer histogram and every moved cable address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Hecke TeamScales Filter

variable {J : Type*} [Fintype J] {D q : ℕ} {h η : ℝ} (enum : Fin q ≃ Cube D)
variable (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
variable {M : J → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
variable (nWord : J → ℕ) (perm : ∀ j, M j → Equiv.Perm (Cube D))
variable (word : ∀ j, M j → ProductSample (lattice 1) elliptic (Cube D) (nWord j))

/-- Joint polynomial gate bound for any finite sequence of prepared catalogs. -/
theorem finite_histogram_frames :
    ∃ cut F p : ℕ, ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
      let deep := l+2*nWord j
      let tiles := Fintype.card (Cube D → Deck l)
      let bins := Fintype.card (B j).Bin
      cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies L : ℕ), V ≤ 2^k →
        1 ≤ L → deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
        Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
        ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
        ∃ f, f.size ≤ (V+E+tiles+1)*F*L^p ∧
          HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f := by
  classical
  choose cut A a C c H b run using fun j => rawHistogram_frames (B j) enum (perm j) (word j)
  choose F p cost using fun j => histogramCost_polylog (A j) (a j) (C j) (c j) (H j) (b j)
    (Fintype.card (B j).types) (Fintype.card (B j).Bin)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup F,Finset.univ.sup p,?_⟩
  intro j d hd l deep tiles bins hcut Data inst V E k w copies L fit hL hdeep hr hw field home
  obtain ⟨f,hf,sem⟩ := run j d hd ((Finset.le_sup (Finset.mem_univ j)).trans hcut)
    Data V E k w copies fit field home
  have hdl : d+1 ≤ L := (show d+1 ≤ deep+1 by dsimp [deep,l]; omega).trans hdeep
  have hs := cost j V E k d deep (Fintype.card Data) tiles (keyWidth q l) w L hL hdeep hdl hr hw
  refine ⟨f,hf.trans (hs.trans ?_),sem⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
    (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j)))

/-- The public gate count, including epochs and teams, fits the exponent
of Proposition 7.2 under the physical descriptor, tile and word caps. -/
theorem eventually_histogram_work {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000)
    (hτ : 0 < τ) (hτ' : τ < α/100) (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α)
    (hg : 1 ≤ growth) (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
        let deep := l+2*nWord j
        let tiles := Fintype.card (Cube D → Deck l)
        let bins := Fintype.card (B j).Bin
        let L := Z*logWidth r n^u
        cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ), V ≤ 2^k →
          (V+E+tiles+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * TeamScales.width n α) →
          deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
          Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
          ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
            ∃ f, HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f ∧
              (epochs τ n : ℝ)*teams α τ fan n*f.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,F,p,rows⟩ := finite_histogram_frames enum S B nWord perm word
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*p)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num), resources (A*F*(Z:ℝ)^p) (by positivity)] with n localCap budget
  intro r hr hmax j d hd l deep tiles bins L hcut Data inst V E k w copies fit hcap hdeep hrw hsw field home
  obtain ⟨f,hs,sem⟩ := rows j d hd hcut Data V E k w copies L fit (by omega) hdeep hrw hsw field home
  refine ⟨f,sem,?_⟩
  have hc := (localCap r hr hmax).2.1
  simp only [one_mul] at hc
  have vol : growth^epochs τ n*(TeamScales.width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hc.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have size : (f.size : ℝ) ≤ (V+E+tiles+1 : ℝ)*F*((Z : ℝ)*(logWidth r n : ℝ)^u)^p := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*F*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^p) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left vol (by positivity))
      gcongr
      exact size.trans (by gcongr)
    _ = (A*F*(Z : ℝ)^p)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*p) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (budget r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end
