-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0106x0
import OAI.Fused.B0131x3
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import OAI.Fused.B0103x4
import OAI.Fused.B0018
import OAI.Fused.B0108x0
import Mathlib.Data.Sigma.Order
import OAI.Fused.B0021

-- SOURCE OAI.Computability.BorderVNP.DiagonalPaidReplacement
section
/-!
# Paying for a crossing over the formal parameter ring

The shortening tables have entries in the gadget field. The old network
can have parameter monomials as entries. Replacing a group of its wires
keeps all the old local tables, records the positions selected in the new
gadget tables, and preserves the contracted polynomial after interpreting
the gadget counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m j : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget : Type*} [Field E]

/-- Interpret every local counter record as a parameter-ring polynomial. -/
noncomputable def interpretPack (values : Gadget → E) (p : Pack D P bits (Entry Param Gadget)) :
    Pack D P bits (MvPolynomial Param E) :=
  ⟨p.layout, fun v a x => interpret values (p.table v a x)⟩

/-- Local profile tables retain the *one-copy entry addresses*, even when
many equal entries occur or an entry happens to vanish after specialization. -/
noncomputable def profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) :
    (e.profile j p).Tables (Entry Param Gadget) :=
  Profile.tables e.net antipodalPosition
    (fun v => by obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]) j p first
    (fun a v z x => gadget (position ⟨a,v,z,x⟩))

/-- The interpreted tagged profile is the original field-valued profile
extended as constants to the polynomial ring. -/
theorem interpret_profileTags (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (j : ℕ) (p : Fin e.count → ℕ) (first : Fin D × Bool) (v : (e.profile j p).Site) (z x) :
    interpret values (profileTags (Param := Param) e position j p first v z x) =
      C (e.profileTables j p first v z x) := by
  let bound (v : Fin D × Bool) : ‖antipodalPosition v‖ ≤ 1 := by
    obtain ⟨i,b⟩ := v; cases b <;> simp [antipodalPosition]
  let tags (a) : (e.net a).Tables (Entry Param Gadget) := fun v z x => gadget (position ⟨a,v,z,x⟩)
  have h₁ := Profile.map_tables e.net antipodalPosition bound j p first tags
    (interpret values) v z x
  have h₂ := Profile.map_tables e.net antipodalPosition bound j p first e.table
    (C : E →+* MvPolynomial Param E).toMonoidWithZeroHom v z x
  refine h₁.trans (?_ : _ = _)
  apply Eq.trans _ h₂.symm
  have he (a) (v : (e.net a).Site) (z x) :
      interpret values (tags a v z x) = C (e.table a v z x) := by
    change interpret values (gadget (position ⟨a,v,z,x⟩)) = _
    rw [interpret_gadget, lookup]; rfl
  simp only [he]
  rfl

/-- All public histogram choices and each corresponding tagged output.
The original site's tagged factor remains at the exterior of the cut. -/
noncomputable def replace (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (hist : Fin e.count → ℕ)
    (first : Fin D × Bool) : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut S
  let G := bundle.expose (e.profile j hist)
  ⟨O.sew G, O.sewTables G (src.layout.cutTables S src.table)
    (bundle.exposeTables _ (profileTags e position j hist first))⟩

/-- The concrete cable replacement is an ordinary sum over the attained
histograms *in the polynomial ring*. It therefore remains valid for
substituted batches containing original unary powers with poles. -/
theorem value_replacements (src : Pack D P bits (Entry Param Gadget))
    (S : Finset src.layout.Edge) (bundle : Bundle src.layout S (j*m))
    (e : PaidIdentity E D m) (position : e.Entry → Gadget) (first : Fin D × Bool)
    (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i) (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ h ∈ Finset.univ.image (@Profile.histogram e.count j),
        (interpretPack values (replace src S bundle e position h first)).tensor x := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let prof (h : ↥H) := bundle.expose (e.profile j h.val)
  let scalar (h : ↥H) := bundle.exposeTables (e.profile j h.val) (e.profileTables j h.val first)
  let inner (h : ↥H) : (prof h).Tables (MvPolynomial Param E) := fun v a z => C (scalar h v a z)
  have fieldJoint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := E) S s = ∑ h : ↥H, (prof h).value (scalar h) s := by
    rw [bundle.cutEquality_gather]
    simp only [prof, scalar, Bundle.value_expose]
    exact (e.profile_sum j first (bundle.gather s)).symm.trans (Finset.sum_coe_sort H _).symm
  have joint (s : Ports (src.layout.cutWidths S)) :
      src.layout.cutEquality (R := MvPolynomial Param E) S s = ∑ h : ↥H, (prof h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (fieldJoint s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  have h := src.layout.value_replace S (interpretPack values src).table prof inner joint x
  rw [← Finset.sum_coe_sort H]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  let O := src.layout.cut S
  apply congrArg (fun tab : (O.sew (prof t)).Tables (MvPolynomial Param E) =>
    (O.sew (prof t)).value tab x)
  funext v z a
  cases v with
  | inl v => rfl
  | inr v =>
    change C (e.profileTables j t.val first v _ _) = interpret values (profileTags e position j t.val first v _ _)
    exact (interpret_profileTags e position values lookup j t.val first v _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerSites
section
/-! # Reading the unique unary power positions of an expanded pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {Param Gadget Team E : Type*}

/-- Read back the two counter arrays of a passing factor. On a failed factor
the readback is immaterial and is set to zero. -/
def counters (z : Entry Param Gadget) : (Param →₀ ℕ) × (Gadget →₀ ℕ) :=
  WithZero.recZeroCoe 0 Multiplicative.toAdd z

@[simp] theorem counters_passed (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    counters (passed μ δ) = (μ, δ) := rfl

private theorem passed_counters {z : Entry Param Gadget} (hz : z ≠ 0) :
    passed (counters z).1 (counters z).2 = z := by
  induction z using WithZero.recZeroCoe with
  | zero => contradiction
  | coe z => rfl

/-- A product of passing entries retains the sum of both independent tallies. -/
theorem counters_prod {A : Type*} [Fintype A] (f : A → Entry Param Gadget)
    (hp : ∀ i, f i ≠ 0) :
    (∏ i, f i) = passed (∑ i, (counters (f i)).1) (∑ i, (counters (f i)).2) := by
  let g := fun i => Multiplicative.ofAdd (counters (f i))
  have hfg (i) : f i = WithZero.coeMonoidHom (g i) := (passed_counters (hp i)).symm
  simp_rw [hfg]
  rw [← map_prod, ← ofAdd_sum]
  change WithZero.coeMonoidHom (Multiplicative.ofAdd (∑ i, counters (f i))) = _
  apply congrArg (fun z : (Param →₀ ℕ) × (Gadget →₀ ℕ) => WithZero.coeMonoidHom (Multiplicative.ofAdd z))
  apply Prod.ext
  · exact map_sum (AddMonoidHom.fst _ _) _ _
  · exact map_sum (AddMonoidHom.snd _ _) _ _

/-- The original unary positions survive as distinct sites. Outside those
sites no parameter exponent is accumulated, even inside a grouped gadget. -/
structure PowerSites (Team Param Gadget : Type*) (b : ℕ) (N : Network D P bits)
    (tags : N.Tables (Entry Param Gadget)) where
  /-- One physical site per batch, parameter and place in the count word. -/
  site : Team × Param × Fin b ↪ N.Site
  /-- At that site the exponent is zero or the specified power of two. -/
  named : ∀ w z x, (counters (tags (site w) z x)).1 = 0 ∨
    (counters (tags (site w) z x)).1 = Finsupp.single w.2.1 (2 ^ w.2.2.val)
  /-- Every other site is a Boolean or gadget factor with zero parameter tally. -/
  other : ∀ v, v ∉ Set.range site → ∀ z x, (counters (tags v z x)).1 = 0

variable {N : Network D P bits} {tags : N.Tables (Entry Param Gadget)}
variable (sites : PowerSites Team Param Gadget b N tags)

/-- The actual unary selections recovered from a complete network assignment. -/
noncomputable def PowerSites.use (a : N.Assignment) (x : Ports bits) (t : Team)
    (p : Param) (j : Fin b) : Bool :=
  decide ((counters (N.read tags a x (sites.site (t,p,j)))).1 ≠ 0)

variable [Fintype Param] [Fintype Team]

/-- The local tallies at every vertex equal the sum of the readback words
at the surviving unary factors. -/
theorem PowerSites.sum_exponents (a : N.Assignment) (x : Ports bits) :
    (∑ v, (counters (N.read tags a x v)).1) = ∑ t, batchExponent (sites.use a x t) := by
  let F := fun v => (counters (N.read tags a x v)).1
  have hnamed (w : Team × Param × Fin b) : F (sites.site w) =
      Finsupp.single w.2.1 (if sites.use a x w.1 w.2.1 w.2.2 then 2 ^ w.2.2.val else 0) := by
    obtain ⟨t,p,j⟩ := w
    rcases sites.named (t,p,j) (fun e => a e.val) (fun i => x i.val) with hz | hbit
    · change F (sites.site _) = 0 at hz
      simpa only [PowerSites.use, show (counters (N.read tags a x (sites.site (t,p,j)))).1 = 0 from hz,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, Finsupp.single_zero] using hz
    · change F (sites.site _) = Finsupp.single p (2 ^ j.val) at hbit
      have hn : F (sites.site (t,p,j)) ≠ 0 := by simp [hbit]
      change F (sites.site _) = Finsupp.single p (if decide (F (sites.site _) ≠ 0) then _ else _)
      rw [ite_eq_left (decide_eq_true hn)]
      exact hbit
  have hred : (∑ v, F v) = ∑ v ∈ Finset.univ.map sites.site, F v := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    have h : v ∉ Set.range sites.site := fun ⟨w,hw⟩ => hv (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,hw⟩)
    exact sites.other v h _ _
  rw [hred, Finset.sum_map]
  simp only [hnamed, Fintype.sum_prod_type, batchExponent, Finsupp.single_finsetSum]

/-- Every passing assigned term is literally one monomial of degree within
the residue bound, and its coefficient is the product of gadget entries
raised to their counted multiplicities. -/
theorem PowerSites.interpret_assignment [CommSemiring E] (values : Gadget → E)
    (a : N.Assignment) (x : Ports bits) (hpass : assignmentEntry N tags a x ≠ 0) :
    interpret values (assignmentEntry N tags a x) =
      monomial (∑ t, batchExponent (sites.use a x t))
        ((∑ v, (counters (N.read tags a x v)).2).prod fun g n => values g ^ n) := by
  have hv := Finset.prod_ne_zero_iff.mp hpass
  rw [assignmentEntry, counters_prod _ (fun v => hv v (Finset.mem_univ _)),
    interpret_passed, sites.sum_exponents]

/-- The exponents are grouped by original batch; scalar multiplicities
are grouped by the team to which the corresponding site was assigned. -/
noncomputable def PowerSites.tally (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) : Tally Team Param Gadget b where
  powers := sites.use a x
  counts t g := ∑ v : {v : N.Site // owner v = t}, (counters (N.read tags a x v.val)).2 g

omit [Fintype Param] in
/-- The counts sent to the other teams recover every gadget multiplicity. -/
theorem PowerSites.sum_counts (owner : N.Site → Team) (a : N.Assignment)
    (x : Ports bits) (g : Gadget) :
    (∑ t, (sites.tally owner a x).counts t g) = (∑ v, (counters (N.read tags a x v)).2) g := by
  rw [Finsupp.finsetSum_apply]
  exact Fintype.sum_fiberwise owner (fun v => (counters (N.read tags a x v)).2 g)

/-- Interpret all passing assignments in the input format of the residue
reader. Each path is a genuine assignment of every internal cable. -/
theorem PowerSites.value_eq_passing_tallies [Field E] [Fintype Gadget]
    (owner : N.Site → Team) (values : Gadget → E) (x : Ports bits) :
    N.value (fun v a y => interpret values (tags v a y)) x =
      ∑ z : {z : N.Assignment // assignmentEntry N tags z x ≠ 0},
        monomial (sites.tally owner z.val x).exponents
          ((sites.tally owner z.val x).coefficient values) := by
  rw [value_eq_passing_sum]
  rw [Finset.sum_subtype (p := fun z => assignmentEntry N tags z x ≠ 0) _
    (fun z => by simp)]
  apply Finset.sum_congr rfl
  intro z _
  rw [sites.interpret_assignment values z.val x z.property, Finsupp.prod_pow]
  congr 1
  unfold Tally.coefficient
  simp_rw [sites.sum_counts]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerTransport
section
/-! # Transporting the original unary sites through public rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}

/-- Boolean factors carry no powers of the parse parameters. -/
theorem guard_noPower (ok : Prop) [Decidable ok] :
    (counters (if ok then (1 : Entry Param Gadget) else 0)).1 = 0 := by
  split <;> rfl

/-- An entire packed product of scalar gadget entries has zero parameter tally. -/
theorem scalar_product_noPower {I : Type*} [Fintype I] (position : I → Gadget) :
    (counters (∏ i, gadget (Param := Param) (position i))).1 = 0 := by
  rw [counters_prod (fun i => gadget (Param := Param) (position i)) (fun _ => WithZero.coe_ne_zero)]
  simp [gadget]

/-- All three kinds of local box in a profile preserve the zero parameter
tally. The center and terminals check the shared selector, while the bank
accumulates gadget counts over the selected copies. -/
theorem profile_noPower {E : Type*} [Field E] (e : PaidIdentity E D m)
    (pos : e.Entry → Gadget) (j : ℕ) (h : Fin e.count → ℕ) (first : Fin D × Bool)
    (v : (e.profile j h).Site) (a x) :
    (counters (profileTags (Param := Param) e pos j h first v a x)).1 = 0 := by
  rcases v with ⟨⟩ | u | ⟨k,w⟩
  · exact guard_noPower _
  · exact guard_noPower _
  · exact scalar_product_noPower (I := Fin (h k)) _

namespace PowerSites

variable (sites : PowerSites Team Param Gadget b N tags)

/-- Replacing a bundle of cables by an arbitrary network of scalar factors
preserves the injection of the original unary sites. The claim uses
independent incident inputs even for the two ends of a cut cable. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerSites Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact hzero new _ _

/-- Splitting a wire into its ordered bands changes only the lookup
of a local input word. The surviving unary vertices retain their names. -/
noncomputable def bands {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J) :
    PowerSites Team Param Gadget b (N.bands label) (N.bandTables label tags) where
  site := sites.site
  named w _ _ := sites.named w _ _
  other v hv _ _ := sites.other v hv _ _

/-- Adding intermediate sites on routed cables creates only equality guards. -/
noncomputable def subdivision (routes : Network.WireRoutes N) :
    PowerSites Team Param Gadget b (N.subdivide routes) (N.subdivideTables routes tags) where
  site := sites.site.trans Function.Embedding.inl
  named w _ _ := sites.named w _ _
  other v hv z x := by
    rcases v with old | new
    · apply sites.other old _ _ _
      rintro ⟨w,rfl⟩
      exact hv ⟨w,rfl⟩
    · exact guard_noPower _

end PowerSites

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalTallies
section
/-! # Reading per-team tallies after the two ends of a packet are separated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- The independent incident cable words read by every original site. -/
abbrev LocalEdges (N : Network D P bits) :=
  (v : N.Site) → (e : {e : N.Edge // N.src e = v ∨ N.dst e = v}) → Fin (N.width e.val) → Bool

/-- The external port words read by every original site. -/
abbrev LocalPorts (N : Network D P bits) :=
  (v : N.Site) → (i : {i : P // N.attach i = v}) → Fin (bits i.val) → Bool

variable (edges : LocalEdges N) (ports : LocalPorts N)

/-- The bit at an original weighted unary site after its cable word has been supplied. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := sites.site (t,p,j)
  decide ((counters (tags v (edges v) (ports v))).1 ≠ 0)

variable [Fintype Team] [Fintype Param]

/-- The binary powers still form exactly one word per parameter and batch
when different sites receive independent words at former wire ends. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (sites.localUse edges ports t) := by
  let localTags : N.Tables (Entry Param Gadget) := fun v _ _ => tags v (edges v) (ports v)
  let frozen : PowerSites Team Param Gadget b N localTags :=
    ⟨sites.site, fun w _ _ => sites.named w _ _, fun v h _ _ => sites.other v h _ _⟩
  exact frozen.sum_exponents (fun _ _ => false) (fun _ _ => false)

variable {Extra E : Type*} [Fintype Extra]
    (extra : Extra → Entry Param Gadget) (owner : N.Site ⊕ Extra → Team)

/-- Assign host and cube entries to their actual owner teams before taking
scalar subtotals. Only the original weighted sites supply parameter bits. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := sites.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Interpret a passing assigned term, including all the scalar factors
chosen by the independent cube selectors. This formula uses the same
per-team counters read by the entry processor. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (sites.localTally edges ports extra owner).exponents
        ((sites.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (sites.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact sites.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- The coarse degree budget remains valid for every row of the final packet expansion. -/
theorem local_degree_le :
    (sites.localTally edges ports extra owner).exponents.degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) :=
  exponent_degree_le _

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanPowerSites
section
/-! # Tagged physical unary sites after Boolean input rewiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {X W Param Gadget : Type} {s b : ℕ} [Fintype X] [Fintype W] [Fintype Param]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- Integral formal-polynomial entry of each selected binary exponent position. -/
noncomputable def powerWeight (j : Param × Fin b) (z : Bool) : MvPolynomial Param ℤ :=
  if z then MvPolynomial.X j.1 ^ (2^j.2.val) else 1

/-- Named unary factors read the supplying wire. All other physical entries are Boolean checks. -/
noncomputable def powerTags : (layout c weighted).network.Tables (Entry Param Gadget) :=
  fun v a x => if hj : ∃ j, weightSite c weighted j = v then
    let j := hj.choose
    unary j.1 j.2.val (a ⟨weightEdge c weighted j,Or.inr ((weightEdge_dst ..).trans hj.choose_spec)⟩ 0)
  else if (layout c weighted).tables (factor c powerWeight) v a x = 1 then 1 else 0

/-- The tagged entry of the indicated site reads exactly its original count bit. -/
theorem powerTags_at (j : Param × Fin b) (a x) :
    powerTags (Gadget := Gadget) c weighted (weightSite c weighted j) a x =
      unary j.1 j.2.val (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst ..)⟩ 0) := by
  have h : ∃ t, weightSite c weighted t = weightSite c weighted j := ⟨j,rfl⟩
  have he := (weightSite c weighted).injective h.choose_spec
  simp only [powerTags, dite_eq_left h, he]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (weightEdge c weighted) he)

/-- All fine weight occurrences remain distinct after replacing the visible inputs
with public slots, private interior edges and Boolean constants. -/
noncomputable def powerSites : PowerSites Unit Param Gadget b (layout c weighted).network (powerTags c weighted) where
  site := { toFun := fun w => weightSite c weighted w.2
            inj' := fun _ _ h => Prod.ext (Subsingleton.elim ..) ((weightSite c weighted).injective h) }
  named := by
    rintro ⟨_,p,j⟩ a x
    change (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 = 0 ∨
      (counters (powerTags (Gadget := Gadget) c weighted (weightSite c weighted (p,j)) a x)).1 =
        Finsupp.single p (2^j.val)
    rw [powerTags_at]
    cases a ⟨weightEdge c weighted (p,j),Or.inr (weightEdge_dst ..)⟩ 0
    · exact Or.inl rfl
    · exact Or.inr rfl
  other := by
    intro v hv a x
    have h : ¬ ∃ j, weightSite c weighted j = v := fun ⟨j,hj⟩ => hv ⟨((),j),hj⟩
    simp only [powerTags,dite_eq_right h]
    split <;> rfl

/-- The tagged table interpreted over any coefficient ring is exactly the
scalar extension of the corresponding Boolean verifier with integral weights. -/
theorem powerTags_interpret {E : Type*} [CommRing E] (values : Gadget → E) (v a x) :
    interpret values (powerTags c weighted v a x) =
      map (Int.castRingHom E) ((layout c weighted).tables (factor c powerWeight) v a x) := by
  by_cases h : ∃ j, weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := h
    rw [powerTags_at,interpret_unary,weight_table]
    cases a ⟨weightEdge c weighted j,Or.inr (weightEdge_dst ..)⟩ 0 <;> simp [powerWeight]
  · rcases other_tables_zero_one c weighted powerWeight v (fun j he => h ⟨j,he.symm⟩) a x with hv | hv <;>
      simp [powerTags,h,hv]

/-- Interpretation specializes the entire physical network, summing every private bit. -/
theorem powerTags_value {E : Type*} [CommRing E] (values : Gadget → E) (x : X → Bool) :
    (layout c weighted).network.value (fun v z y => interpret values (powerTags c weighted v z y)) (fun i _ => x i) =
      map (Int.castRingHom E) ((layout c weighted).network.value
        ((layout c weighted).tables (factor c powerWeight)) (fun i _ => x i)) := by
  simp_rw [powerTags_interpret]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPowerWords
section
/-!
# Unary count words inside packed local boxes

Several weighted unary factors can occupy one public cell. A local assignment
of that cell's fine variables determines their individual use bits. Grouping
several copies into a shared cable changes these use bits only by slicing the
word read at the public vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

/-- A unary power occurrence, indexed by its original batch, parameter, and bit. -/
abbrev PowerSlot (Team Param : Type*) (b : ℕ) := Team × Param × Fin b

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)}

/-- Formal exponent contributed by one unary use bit. -/
noncomputable def slotPower (w : PowerSlot Team Param b) (bit : Bool) : Param →₀ ℕ :=
  Finsupp.single w.2.1 (if bit then 2 ^ w.2.2.val else 0)

omit [Fintype Team] [Fintype Param] in
@[simp] theorem slotPower_false (w : PowerSlot Team Param b) : slotPower w false = 0 := by
  simp [slotPower]

/-- Selected powers at a cell, with one unique physical owner for every
original occurrence. The owner map need not be injective. -/
structure PowerWords (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) (tags : N.Tables (Entry Param Gadget)) where
  /-- Current host site of each original unary factor. -/
  site : PowerSlot Team Param b → N.Site
  /-- Read the selected original bits from the current local words. -/
  selected : N.Tables (PowerSlot Team Param b → Bool)
  /-- Only the owning host can activate an occurrence. -/
  located : ∀ v z x w, selected v z x w = true → site w = v
  /-- The sum of all recorded contributions is the local parameter exponent. -/
  exact : ∀ v z x, (counters (tags v z x)).1 = ∑ w, slotPower w (selected v z x w)

namespace PowerWords

variable (words : PowerWords Team Param Gadget b N tags)
    (edges : PowerSites.LocalEdges N) (ports : PowerSites.LocalPorts N)

/-- Extract each selected bit at its one physical owner. -/
noncomputable def localUse (t : Team) (p : Param) (j : Fin b) : Bool :=
  let v := words.site (t,p,j)
  words.selected v (edges v) (ports v) (t,p,j)

/-- Even if a single box contains many unary occurrences and opposite
endpoints receive different words, every parameter power is tallied once. -/
theorem sum_local_exponents :
    (∑ v, (counters (tags v (edges v) (ports v))).1) =
      ∑ t, batchExponent (words.localUse edges ports t) := by
  simp_rw [words.exact]
  rw [Finset.sum_comm]
  have h (w : PowerSlot Team Param b) :
      (∑ v, slotPower w (words.selected v (edges v) (ports v) w)) =
        slotPower w (words.selected (words.site w) (edges _) (ports _) w) := by
    apply Finset.sum_eq_single (words.site w)
    · intro v _ hv
      have hfalse : words.selected v (edges v) (ports v) w = false := by
        cases hbit : words.selected v (edges v) (ports v) w with
        | false => rfl
        | true => exact False.elim (hv (words.located v _ _ w hbit).symm)
      simp [hfalse]
    · simp
  simp_rw [h]
  simp only [PowerSlot, Fintype.sum_prod_type, slotPower, batchExponent,
    Finsupp.single_finsetSum, localUse]
  rfl

variable {Extra E : Type*} [Fintype Extra] (extra : Extra → Entry Param Gadget)
    (owner : N.Site ⊕ Extra → Team)

/-- The subtotals of the actual grouped host factors and the extra cube positions. -/
noncomputable def localTally : Tally Team Param Gadget b where
  powers := words.localUse edges ports
  counts t g := ∑ v : {v : N.Site ⊕ Extra // owner v = t},
    (counters (v.val.elim (fun w => tags w (edges w) (ports w)) extra)).2 g

/-- Every passing grouped host and packet term evaluates to the monomial
specified by the subtotals of the respective cells and cube vertices. -/
theorem interpret_local_product [Field E] [Fintype Gadget] (values : Gadget → E)
    (hscalar : ∀ i, (counters (extra i)).1 = 0)
    (hpass : (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) ≠ 0) :
    interpret values ((∏ v, tags v (edges v) (ports v)) * (∏ i, extra i)) =
      monomial (words.localTally edges ports extra owner).exponents
        ((words.localTally edges ports extra owner).coefficient values) := by
  let factors : N.Site ⊕ Extra → Entry Param Gadget :=
    Sum.elim (fun v => tags v (edges v) (ports v)) extra
  have hsplit : (∏ v, factors v) = (∏ v, tags v (edges v) (ports v)) * (∏ i, extra i) :=
    Fintype.prod_sum_type factors
  rw [← hsplit] at hpass ⊢
  have hp := Finset.prod_ne_zero_iff.mp hpass
  rw [counters_prod factors (fun i => hp i (Finset.mem_univ _)), interpret_passed]
  have hμ : (∑ v, (counters (factors v)).1) = (words.localTally edges ports extra owner).exponents := by
    rw [Fintype.sum_sum_type]
    simp only [factors, Sum.elim_inl, Sum.elim_inr, hscalar, Finset.sum_const_zero, add_zero]
    exact words.sum_local_exponents edges ports
  rw [hμ, Finsupp.prod_pow]
  apply congrArg (monomial _)
  unfold Tally.coefficient
  apply Finset.prod_congr rfl
  intro g _
  apply congrArg (fun i : ℕ => values g ^ i)
  rw [Finsupp.finsetSum_apply]
  exact (Fintype.sum_fiberwise owner (fun v => (counters (factors v)).2 g)).symm

/-- Transport grouped words across cutting and sewing. New local boxes
may contain arbitrarily many scalar gadget factors. -/
noncomputable def cutSew (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (inner : G.Tables (Entry Param Gadget))
    (hzero : ∀ v z x, (counters (inner v z x)).1 = 0) :
    PowerWords Team Param Gadget b ((N.cut S).sew G)
      ((N.cut S).sewTables G (N.cutTables S tags) inner) where
  site w := .inl (words.site w)
  selected := (N.cut S).sewTables G (N.cutTables S words.selected) (fun _ _ _ _ => false)
  located v z x w hbit := by
    rcases v with old | new
    · exact congrArg Sum.inl (words.located old _ _ w hbit)
    · contradiction
  exact v z x := by
    rcases v with old | new
    · exact words.exact old _ _
    · change (counters (inner new _ _)).1 = ∑ w, slotPower w false
      simp only [slotPower_false, Finset.sum_const_zero]
      exact hzero new _ _

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInitialSiteWords
section
/-! # Reading a single fine unary site as a one-bit power word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerSites

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (sites : PowerSites Team Param Gadget b N tags)

/-- Before any boxes are merged, each named site selects only its unique
occurrence, exactly when its fine parameter tally is nonzero. -/
noncomputable def toWords : PowerWords Team Param Gadget b N tags where
  site := sites.site
  selected v z x w := decide (sites.site w = v ∧ (counters (tags v z x)).1 ≠ 0)
  located v z x w h := (of_decide_eq_true h).1
  exact v z x := by
    by_cases hz : (counters (tags v z x)).1 = 0
    · simp [hz]
    obtain ⟨w,rfl⟩ : v ∈ Set.range sites.site :=
      by_contra fun hv => hz (sites.other v hv z x)
    have hw := (sites.named w z x).resolve_left hz
    conv_lhs => rw [hw]
    symm
    calc
      _ = slotPower w (decide (sites.site w = sites.site w ∧ (counters (tags (sites.site w) z x)).1 ≠ 0)) := by
        apply Finset.sum_eq_single w
        · intro u _ hu
          have hne : sites.site u ≠ sites.site w := sites.site.injective.ne hu
          simp [hne]
        · simp
      _ = Finsupp.single w.2.1 (2 ^ w.2.2.val) := by simp [hz, slotPower]

end Diagonal.CellEntries.PowerSites

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenBundleCost
section
/-!
# The saving of the physical histogram network after insertion

A bundle can be assembled from any finite set of intervals with the
required width in each direction. Sorting the public cable names and
then the within-cable indices gives the common order used at both ends.
After placement, the saving includes each interval's individual hooks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Bundle

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {S : Finset N.Edge} {w : ℕ}

/-- Sort matched intervals by cable name, then by the bit index within a cable.
Matching the width in each axis suffices to construct a bundle. -/
noncomputable def sorted [LinearOrder N.Edge] (axis : ↥S → Fin D) (positive : ↥S → Bool)
    (hw : ∀ d, (∑ e : {e : ↥S // axis e = d}, N.width e.val.val) = w) : Bundle N S w where
  axis := axis
  positive := positive
  order d :=
    let W := Σₗ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)
    (Fintype.orderIsoFinOfCardEq W (by
      change Fintype.card (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) = w
      simpa using hw d)).symm.toEquiv

/-- Width in each matched direction is the common terminal width. -/
theorem axisWidth (b : Bundle N S w) (d : Fin D) :
    (∑ e : {e : ↥S // b.axis e = d}, N.width e.val.val) = w := by
  simpa using Fintype.card_congr (b.order d)

/-- Matched bit width, with one copy per old cable. -/
theorem totalWidth (b : Bundle N S w) : (∑ e : ↥S, N.width e.val) = D * w := by
  rw [← Fintype.sum_fiberwise b.axis (fun e : ↥S => N.width e.val)]
  simp [b.axisWidth]

/-- Width delivered to the replacement, counting both endpoint hooks. -/
theorem hookWidth (b : Bundle N S w) :
    (∑ p : N.CutPorts S, (N.cutWidths S p : ℝ)) = 2 * (D : ℝ) * w := by
  rw [Fintype.sum_sum_type]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  change (∑ e : ↥S, (N.width e.val : ℝ)) + (∑ e : ↥S, (N.width e.val : ℝ)) = _
  linarith only [h]

/-- For equal-length old segments the matched length is exactly half the
segment length times the sum of the widths of the individual endpoint hooks. -/
theorem selectedLength_eq {H : Type*} [PseudoMetricSpace H] (b : Bundle N S w) (place : N.Site → H) (s : ℝ)
    (hlen : ∀ e : ↥S, dist (place (N.src e.val)) (place (N.dst e.val)) = 2*s) :
    selectedLength N place S = s * ∑ p : N.CutPorts S, (N.cutWidths S p : ℝ) := by
  unfold selectedLength
  simp_rw [hlen]
  rw [← Finset.sum_mul, b.hookWidth]
  have h : (∑ e : ↥S, (N.width e.val : ℝ)) = (D : ℝ) * w := by exact_mod_cast b.totalWidth
  rw [h]; ring

variable {I : Type*} [Fintype I]

/-- Each paid identity admits a single strictly positive saving and radius
for every group of matched intervals and every attained histogram. The charged
output is the sewn network on the original external ports. -/
theorem paid_host_saving {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ s ∈ Set.Icc (0 : ℝ) h,
      ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits)
        (place : N.Site → HyperbolicHost I) (charged : N.Edge → Bool) (S : Finset N.Edge),
      (∀ c ∈ S, charged c = true) → ∀ j (b : Bundle N S (j*m))
        (hist : Fin e.count → ℕ), (∑ a, hist a) = j →
      ∀ (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
        (center : HyperbolicHost I),
      (∀ c : ↥S, dist (place (N.src c.val)) (place (N.dst c.val)) = 2*s) →
      (∀ q : N.CutPorts S, dist (oldEndpoint N S place q)
        (shiftTo center (productLine (axes (antipodalPosition (b.terminal q))) s)) ≤ ν/4*s) →
      let G := b.expose (e.profile j hist)
      let sites := fun v => shiftTo center (productChart (s • axes (G.position v)))
      chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
        chargedLength N place charged - (ν/2) * selectedLength N place S := by
  obtain ⟨ν, hν, hbudget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h, hh, hscale⟩ := place_profile_saving (I := I) hν
  refine ⟨ν, hν, h, hh, ?_⟩
  intro s hs P bits N place charged S hc j b hist hj axes center hlen hnear G sites
  apply chargedLength_replace_le N place charged S hc G sites
  have hcost : G.cost ≤ (1-ν) * ∑ q : N.CutPorts S, (N.cutWidths S q : ℝ) := by
    rw [b.hookWidth, Nat.cast_mul]
    change (e.profile j hist).cost ≤ _
    convert hbudget j hist hj using 1
    ring
  have hnear' (q : N.CutPorts S) : dist (oldEndpoint N S place q)
      (shiftTo center (productLine (axes (G.position (G.attach q))) s)) ≤ ν/4*s := by
    change dist _ (shiftTo center (productLine
      (axes ((e.profile j hist).position ((e.profile j hist).attach (b.terminal q)))) s)) ≤ _
    rw [e.profile_placedAt j hist (b.terminal q)]
    exact hnear q
  have hactual := hscale s hs G axes center (oldEndpoint N S place) hcost hnear'
  rw [b.selectedLength_eq place s hlen]
  simpa only [mul_assoc] using hactual

end Shortening.Bundle

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressPartition
section
/-!
# Simultaneous replacements at disjoint seed addresses

A seed partition tags each matched interval at both its old endpoints. The
tensor of a disjoint union of profile networks is their ordinary product,
including when their widths and port sets differ from seed to seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A]

/-- Selected cables grouped by seed address. -/
structure AddressPartition (N : Network D P bits) (A : Type) where
  /-- Matched intervals for each seed. -/
  part : A → Finset N.Edge
  /-- A matched interval belongs to just one seed. -/
  unique : ∀ {a b c}, c ∈ part a → c ∈ part b → a = b

namespace AddressPartition

variable (t : AddressPartition N A)

/-- All matched intervals in a combining step. -/
noncomputable def selected : Finset N.Edge := Finset.univ.biUnion t.part

/-- Regard one seed's selected interval as a globally selected interval. -/
def includeEdge (a : A) (e : ↥(t.part a)) : ↥t.selected :=
  ⟨e.val, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, e.property⟩⟩

/-- Including all tagged interval names gives a bijection onto the global names. -/
noncomputable def edgeIndex : (Σ a, ↥(t.part a)) ≃ ↥t.selected :=
  Equiv.ofBijective (fun e => t.includeEdge e.1 e.2) <| by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ h
      have hval : e.val = f.val := congrArg Subtype.val h
      obtain rfl := t.unique e.property (hval ▸ f.property)
      congr 1; exact Subtype.ext hval
    · rintro ⟨e, he⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp he
      exact ⟨⟨a, e, ha⟩, rfl⟩

/-- A port at one seed retains its old source/destination slot. -/
def includePort (a : A) : N.CutPorts (t.part a) → N.CutPorts t.selected :=
  Sum.map (t.includeEdge a) (t.includeEdge a)

/-- The union of local slot names gives a bijection onto all the cut ends. -/
noncomputable def portIndex : (Σ a, N.CutPorts (t.part a)) ≃ N.CutPorts t.selected :=
  Equiv.ofBijective (fun q => t.includePort q.1 q.2) <| by
    constructor
    · rintro ⟨a, u | u⟩ ⟨b, v | v⟩ h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inl.inj h)
        cases he
        rfl
      · cases h
      · cases h
      · have he : (⟨a,u⟩ : Σ a, ↥(t.part a)) = ⟨b,v⟩ :=
          t.edgeIndex.injective (Sum.inr.inj h)
        cases he
        rfl
    · rintro (e | e) <;> obtain ⟨⟨a,u⟩, he⟩ := t.edgeIndex.surjective e
      · exact ⟨⟨a,.inl u⟩, congrArg Sum.inl he⟩
      · exact ⟨⟨a,.inr u⟩, congrArg Sum.inr he⟩

/-- Read a seed's interval words from the joint vector of cut slots. -/
def inputs (s : Ports (N.cutWidths t.selected)) (a : A) : Ports (N.cutWidths (t.part a))
  | .inl e => s (.inl (t.includeEdge a e))
  | .inr e => s (.inr (t.includeEdge a e))

/-- The joint wire tensor is exactly the product of the wire equalities at the seeds. -/
theorem equality_product {R : Type*} [CommSemiring R] (s : Ports (N.cutWidths t.selected)) :
    N.cutEquality t.selected s = ∏ a, (N.cutEquality (t.part a) (t.inputs s a) : R) := by
  unfold Network.cutEquality
  rw [Fintype.prod_boole]
  have he : ((fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)) ↔
      ∀ a, (fun e : ↥(t.part a) => t.inputs s a (.inl e)) = fun e => t.inputs s a (.inr e) := by
    constructor
    · intro h a; funext e; exact congrFun h (t.includeEdge a e)
    · intro h; funext e
      obtain ⟨⟨a,u⟩, rfl⟩ := t.edgeIndex.surjective e
      exact congrFun (h a) u
  by_cases h : (fun e : ↥t.selected => s (.inl e)) = fun e => s (.inr e)
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))

/-- Disjoint union of the seed gadgets, exposing ports indexed by the global cut. -/
noncomputable def parallel : Network D (N.CutPorts t.selected) (N.cutWidths t.selected) where
  Site := Σ a, (G a).Site
  Edge := Σ a, (G a).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (G e.1).src e.2⟩
  dst e := ⟨e.1, (G e.1).dst e.2⟩
  width e := (G e.1).width e.2
  attach q := let z := t.portIndex.symm q; ⟨z.1, (G z.1).attach z.2⟩
  position v := (G v.1).position v.2
  in_ball v := (G v.1).in_ball v.2

/-- The global port for a local endpoint still attaches at that endpoint's chosen site. -/
theorem attach_include (a : A) (q : N.CutPorts (t.part a)) :
    (t.parallel G).attach (t.includePort a q) = ⟨a, (G a).attach q⟩ := by
  let attach := fun z : Σ a, N.CutPorts (t.part a) => (⟨z.1, (G z.1).attach z.2⟩ : Σ a, (G a).Site)
  exact congrArg attach (t.portIndex.symm_apply_apply ⟨a,q⟩)

variable {R : Type*} [CommSemiring R]

/-- Tables on the disjoint union read only the tagged local cables and old endpoint slots. -/
noncomputable def parallelTables (table : ∀ a, (G a).Tables R) : (t.parallel G).Tables R := by
  intro v z x
  rcases v with ⟨a,v⟩
  apply table a v
  · intro e; exact z ⟨⟨a,e.val⟩, e.property.imp (congrArg (Sigma.mk a)) (congrArg (Sigma.mk a))⟩
  · rintro ⟨q | q, h⟩
    · exact x ⟨t.includePort a (.inl q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩
    · exact x ⟨t.includePort a (.inr q), (t.attach_include G a _).trans (congrArg (Sigma.mk a) h)⟩

/-- Actual independent assignments at each seed factor the tensor of their parallel union. -/
theorem parallel_value (table : ∀ a, (G a).Tables R) (s : Ports (N.cutWidths t.selected)) :
    (t.parallel G).value (t.parallelTables G table) s =
      ∏ a, (G a).value (table a) (t.inputs s a) := by
  let e : (t.parallel G).Assignment ≃ ∀ a, (G a).Assignment :=
    Equiv.piCurry fun a (c : (G a).Edge) => Fin ((G a).width c) → Bool
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro z
  refine (Fintype.prod_sigma (fun v : Σ a, (G a).Site =>
    (t.parallel G).read (t.parallelTables G table) z s v)).trans ?_
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (table a v _)
  funext q
  rcases q with ⟨q | q, h⟩ <;> rfl

end AddressPartition
end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervals
section
/-!
# Allocating the actual intervals at every seed

Within each bin the charged bits are numbered in lexicographic cable-name
and bit-ordinal order. Direction `i` uses pool `i` of the permuted bin, with
one common, whole-block prefix at every direction. An uncharged cable uses
only its tail.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The charged bits in a bin, tagged by their public old cable name. -/
abbrev BinBits (a : A) := Σ e : {c : N.Edge // bin c = some a}, Fin (N.width e.val)

/-- Integral bin population before any pool cuts. -/
noncomputable def count (a : A) := Fintype.card (BinBits N bin a)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

private noncomputable abbrev cableOrder : LinearOrder N.Edge :=
  LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective

attribute [local instance] cableOrder

/-- Enumerate all the bin's bits, with each cable consecutive and its bits increasing. -/
noncomputable def rank (a : A) : BinBits N bin a ≃ Fin (count N bin a) :=
  (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.toEquiv

/-- The bin numbering is increasing on every old cable. -/
theorem rank_mono (a : A) (e : {c : N.Edge // bin c = some a}) :
    Monotone fun k : Fin (N.width e.val) => (rank N bin a ⟨e,k⟩).val := by
  intro k l h
  apply (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.monotone
  exact Sigma.Lex.right _ _ h

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Number of whole width-`m` blocks available on every direction of a seed. -/
noncomputable def blocks (a : A) : ℕ :=
  Epoch.leastCount (fun i : Fin D => count N bin (perm i a) / D) / m

/-- Actual width selected by the seed in each of its bins. -/
noncomputable def common (a : A) : ℕ := blocks N bin perm m a * m

/-- Total matched width is precisely the pooled-bit count used in (6.3). -/
theorem pooledBits_eq (a : A) :
    Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) = D * common N bin perm m a := by
  simp [Epoch.pooledBits, common, blocks, Nat.mul_comm]

/-- Width per direction, expressed as pooled bits divided by the dimension. -/
theorem common_eq_pooled_div (a : A) :
    common N bin perm m a = Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) / D := by
  rw [pooledBits_eq, Nat.mul_div_cancel_left _ (NeZero.pos D)]

/-- Length of the prefix selected in pool `i` of actual bin `c`. -/
noncomputable def take (c : A) (i : Fin D) : ℕ := common N bin perm m ((perm i).symm c)

/-- Every matched prefix fits inside its own direction pool. -/
theorem take_le (c : A) (i : Fin D) : take N bin perm m c i ≤ count N bin c / D := by
  let a := (perm i).symm c
  let f := fun j : Fin D => count N bin (perm j a) / D
  have hmin : Epoch.leastCount f ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Nat.div_mul_le_self (Epoch.leastCount f) m).trans (by simpa [f, a] using hmin)

/-- Physical band containing one bit of one old cable. -/
noncomputable def label (e : N.Edge) (k : Fin (N.width e)) : Band D :=
  match h : bin e with
  | none => none
  | some c => poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨⟨e,h⟩, k⟩).val

/-- On a charged cable the bit's pool is read from its sorted bin ordinal. -/
theorem label_at {c : A} (e : {e : N.Edge // bin e = some c}) (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨e,k⟩).val := by
  unfold label
  split
  · rename_i he
    cases he.symm.trans e.property
  · rename_i b he
    obtain rfl := Option.some.inj (he.symm.trans e.property)
    rfl

private theorem label_none (e : N.Edge) (h : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i b he
    cases he.symm.trans h

/-- The split layout has a matched and residual band per direction and one tail per cable. -/
noncomputable abbrev layout := N.bands (label N bin perm m)

/-- The number of pieces per old cable is bounded independently of its bit width. -/
theorem card_layout : Fintype.card (layout N bin perm m).Edge = Fintype.card N.Edge * (2 * D + 1) := by
  change Fintype.card (N.Edge × Band D) = _
  simp [Band, Nat.mul_comm]

/-- Each old cable has exactly one available piece name per band, including empty pieces. -/
theorem pieces_per_cable (e : N.Edge) :
    Fintype.card {c : (layout N bin perm m).Edge // c.1 = e} = 2 * D + 1 := by
  let E : {c : (layout N bin perm m).Edge // c.1 = e} ≃ Band D := {
    toFun c := c.val.2
    invFun b := ⟨(e,b), rfl⟩
    left_inv c := by
      rcases c with ⟨⟨u,b⟩,h⟩
      change u = e at h
      subst u
      rfl
    right_inv _ := rfl }
  simpa [Band, Nat.mul_comm] using Fintype.card_congr E

/-- At either endpoint every band is a single contiguous interval of old bit ordinals. -/
theorem label_convex (e : N.Edge) {k l t : Fin (N.width e)} (hkl : k ≤ l) (hlt : l ≤ t)
    {band : Band D} (hk : label N bin perm m e k = band) (ht : label N bin perm m e t = band) :
    label N bin perm m e l = band := by
  cases h : bin e with
  | none => exact (label_none N bin perm m e h l).trans ((label_none N bin perm m e h k).symm.trans hk)
  | some c =>
    let e' : {e : N.Edge // bin e = some c} := ⟨e,h⟩
    rw [label_at N bin perm m e' k] at hk
    rw [label_at N bin perm m e' t] at ht
    rw [label_at N bin perm m e' l]
    have h₁ := rank_mono N bin c e' hkl
    have h₂ := rank_mono N bin c e' hlt
    cases band with
    | none => rw [poolLabel_tail (take_le N bin perm m c)] at hk ⊢; exact hk.trans h₁
    | some z =>
      rcases z with ⟨i,b⟩
      cases b
      · rw [poolLabel_residual (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩
      · rw [poolLabel_prefix (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressReplacement
section
/-!
# Exact combining step for all seed addresses

One public profile is a tuple of attained histograms, one per seed. The
combined profile network has one physical copy of the appropriate selector
wiring at each seed; its internal wire assignments remain private.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (e : PaidIdentity K D m) (j : A → ℕ)

/-- Public counts at each seed: the histogram must be attained by a word of
the matched block length, including the unique empty word at an empty match. -/
abbrev ProfileCounts := ∀ a : A, ↥(Finset.univ.image (@Profile.histogram e.count (j a)))

omit [Fintype A] in
/-- Counts in an attained histogram sum to the number of matched blocks. -/
theorem profileCounts_total (q : ProfileCounts e j) (a : A) :
    ∑ u, (q a).val u = j a := by
  obtain ⟨word, _, hw⟩ := Finset.mem_image.mp (q a).property
  rw [← hw]
  simpa using (Profile.cableWidth word rfl (fun _ => 1)).symm

variable {p : Pack D P bits K} (t : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (t.part a) (j a * m))

/-- Concrete local histogram network on the slots exposed by this seed. -/
noncomputable def seedNetwork (q : ProfileCounts e j) (a : A) :=
  (b a).expose (e.profile (j a) (q a).val)

/-- Local tables that enforce the histogram and the order of the selected old slots. -/
noncomputable def seedTables (first : Fin D × Bool) (q : ProfileCounts e j) (a : A) :
    (seedNetwork e j t b q a).Tables K :=
  (b a).exposeTables _ (e.profileTables (j a) (q a).val first)

/-- Product of all physical seed networks realizes the joint wire equality
when summed over all public profile tuples. -/
theorem sum_seedNetworks (first : Fin D × Bool) (s : Ports (p.layout.cutWidths t.selected)) :
    p.layout.cutEquality t.selected s = ∑ q : ProfileCounts e j,
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)) s := by
  rw [t.equality_product]
  simp only [AddressPartition.parallel_value]
  let H := fun a => Finset.univ.image (@Profile.histogram e.count (j a))
  let val := fun a (q : ↥(H a)) =>
    (e.profile (j a) q.val).value (e.profileTables (j a) q.val first) ((b a).gather (t.inputs s a))
  have hsum (a : A) : p.layout.cutEquality (t.part a) (t.inputs s a) = ∑ q : ↥(H a), val a q := by
    rw [(b a).cutEquality_gather]
    exact (e.profile_sum (j a) first _).symm.trans (Finset.sum_coe_sort (H a) _).symm
  simp_rw [hsum, Fintype.prod_sum]
  rfl

/-- One simultaneous shortening operation. Its choices depend only on the
public tuple of histogram counts. -/
noncomputable def combineSeeds (first : Fin D × Bool) : Replacement p := by
  let ix := (Fintype.equivFin (ProfileCounts e j)).symm
  exact {
    cables := t.selected
    count := Fintype.card (ProfileCounts e j)
    profile i := t.parallel (seedNetwork e j t b (ix i))
    entry i := t.parallelTables _ (seedTables e j t b first (ix i))
    joint s := (sum_seedNetworks e j t b first s).trans (ix.sum_comp (fun q =>
      (t.parallel (seedNetwork e j t b q)).value
        (t.parallelTables _ (seedTables e j t b first q)) s)).symm }

/-- The concrete output pack indexed directly by its public histogram tuple. -/
noncomputable def seedOutput (first : Fin D × Bool) (q : ProfileCounts e j) : Pack D P bits K :=
  let G := t.parallel (seedNetwork e j t b q)
  let T := t.parallelTables (seedNetwork e j t b q) (seedTables e j t b first q)
  ⟨(p.layout.cut t.selected).sew G, (p.layout.cut t.selected).sewTables G
    (p.layout.cutTables t.selected p.table) T⟩

/-- The direct histogram indexing gives exactly the summands of the adaptive step. -/
theorem branch_eq_seedOutput (first : Fin D × Bool) (i : Fin (Fintype.card (ProfileCounts e j))) :
    (combineSeeds e j t b first).branch i =
      seedOutput e j t b first ((Fintype.equivFin (ProfileCounts e j)).symm i) := rfl

/-- The pointwise pack identity, summed over the public count tuples themselves. -/
theorem sum_seedOutputs (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ q : ProfileCounts e j, (seedOutput e j t b first q).tensor x :=
  p.layout.value_replace t.selected p.table _ _ (sum_seedNetworks e j t b first) x

/-- Independent simultaneous profile choices give an exact sum of actual
full packs, valid under every assignment to the original free connections. -/
theorem combineSeeds_exact (first : Fin D × Bool) (x : Ports bits) :
    p.tensor x = ∑ i, ((combineSeeds e j t b first).branch i).tensor x :=
  (combineSeeds e j t b first).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAddressCost
section
/-!
# Charged length of a simultaneous profile replacement

The joint profile retains the unselected part of the exterior once. Its
other cables partition into hooks and internal profile cables at the
individual seed addresses, including their selector wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable {A : Type} [Fintype A] {H : Type*} [PseudoMetricSpace H] (t : AddressPartition N A)
variable (place : N.Site → H)
variable (G : ∀ a, Network D (N.CutPorts (t.part a)) (N.cutWidths (t.part a)))
variable (sites : ∀ a, (G a).Site → H)

/-- Independent seed networks keep their own site placements. -/
def AddressPartition.parallelSites : (t.parallel G).Site → H :=
  fun v => sites v.1 v.2

/-- The selected old length is the sum over seeds. -/
theorem AddressPartition.selectedLength_sum :
    selectedLength N place t.selected = ∑ a, selectedLength N place (t.part a) := by
  let f := fun c : ↥t.selected => (N.width c.val : ℝ) * dist (place (N.src c.val)) (place (N.dst c.val))
  exact (t.edgeIndex.sum_comp f).symm.trans (Fintype.sum_sigma _)

/-- Internal charged cost of the joint profile is the sum over seed gadgets. -/
theorem AddressPartition.placedCost_parallel :
    placedCost (t.parallel G) (t.parallelSites G sites) = ∑ a, placedCost (G a) (sites a) :=
  Fintype.sum_sigma _

/-- Each endpoint hook belongs to the unique seed that selected its interval. -/
theorem AddressPartition.hookCost_parallel :
    hookCost (t.parallel G) (t.parallelSites G sites) (oldEndpoint N t.selected place) =
      ∑ a, hookCost (G a) (sites a) (oldEndpoint N (t.part a) place) := by
  let f := fun q : N.CutPorts t.selected => (N.cutWidths t.selected q : ℝ) *
    dist (oldEndpoint N t.selected place q) (t.parallelSites G sites ((t.parallel G).attach q))
  refine (t.portIndex.sum_comp f).symm.trans ((Fintype.sum_sigma _).trans ?_)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  change f (t.includePort a q) = _
  dsimp only [f]
  rw [t.attach_include G a q]
  cases q <;> rfl

/-- One profile's actual charged output: it loses all matched old wires and
pays for all hooks and profile interiors. -/
theorem AddressPartition.chargedLength_parallel (charged : N.Edge → Bool)
    (hc : ∀ a c, c ∈ t.part a → charged c = true) :
    chargedLength ((N.cut t.selected).sew (t.parallel G))
        (Sum.elim place (t.parallelSites G sites)) (profileCharges N t.selected _ charged) =
      chargedLength N place charged - (∑ a, selectedLength N place (t.part a)) +
        ∑ a, (placedCost (G a) (sites a) + hookCost (G a) (sites a) (oldEndpoint N (t.part a) place)) := by
  have hall (c : N.Edge) (hc' : c ∈ t.selected) : charged c = true := by
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hc'
    exact hc a c ha
  rw [chargedLength_replace N place charged t.selected hall, t.selectedLength_sum place,
    t.placedCost_parallel, t.hookCost_parallel, Finset.sum_add_distrib]

/-- Geometric data selected by the motion and bin at a single seed. -/
structure SeedChart (I : Type*) [Fintype I] (D : ℕ) where
  /-- Half the common length of matched segments. -/
  radius : ℝ
  /-- Directions of the representative orthogonal crossing. -/
  axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ)
  /-- Representative center in the lifted host. -/
  center : HyperbolicHost I

variable {I : Type*} [Fintype I]

/-- Actual host position of an inserted site. -/
noncomputable def SeedChart.atSite (c : SeedChart I D) (z : EuclideanSpace ℝ (Fin D)) :=
  shiftTo c.center (productChart (c.radius • c.axes z))

/-- Canonical endpoint toward which an old slot is hooked. -/
noncomputable def SeedChart.atTerminal (c : SeedChart I D) (q : Fin D × Bool) :=
  shiftTo c.center (productLine (c.axes (antipodalPosition q)) c.radius)

variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m) (j : A → ℕ)
variable (p : Pack D P bits K) (u : AddressPartition p.layout A)
variable (b : ∀ a, Bundle p.layout (u.part a) (j a * m))

/-- Total charged length of the actual network for a joint histogram tuple. -/
noncomputable def combinedLength (oldSites : p.layout.Site → HyperbolicHost I)
    (charged : p.layout.Edge → Bool) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j u b q
  let host := fun a v => (charts a).atSite ((nets a).position v)
  chargedLength ((p.layout.cut u.selected).sew (u.parallel nets))
    (Sum.elim oldSites (u.parallelSites nets host)) (profileCharges p.layout u.selected _ charged)

/-- For every simultaneous profile, the sewn pack saves a fixed fraction
of the sum of the actually matched old lengths. The constants precede
the pack, seed addresses, subdivisions, and public counts. -/
theorem combinedLength_saving (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (u : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (u.part a) (j a * m))
      (oldSites : p.layout.Site → HyperbolicHost I) (charged : p.layout.Edge → Bool)
      (charts : A → SeedChart I D),
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ u.part a → charged c = true) →
      (∀ a (c : ↥(u.part a)), dist (oldSites (p.layout.src c.val)) (oldSites (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a (q : p.layout.CutPorts (u.part a)), dist (oldEndpoint p.layout (u.part a) oldSites q)
        ((charts a).atTerminal ((b a).terminal q)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedLength e j p u b oldSites charged charts q ≤
        chargedLength p.layout oldSites charged - (ν/2) * ∑ a, selectedLength p.layout oldSites (u.part a) := by
  obtain ⟨ν, hν, h, hh, save⟩ := Bundle.paid_host_saving (I := I) e hD hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro P bits p A _ u j b oldSites charged charts hr hc hl hn q
  let nets := seedNetwork e j u b q
  let sites := fun a v => (charts a).atSite ((nets a).position v)
  have hlocal (a : A) : placedCost (nets a) (sites a) +
      hookCost (nets a) (sites a) (oldEndpoint p.layout (u.part a) oldSites) ≤
      selectedLength p.layout oldSites (u.part a) - ν/2 * selectedLength p.layout oldSites (u.part a) := by
    have h' := save (charts a).radius (hr a) p.layout oldSites charged (u.part a) (hc a)
      (j a) (b a) (q a).val (profileCounts_total e j q a) (charts a).axes (charts a).center (hl a) (hn a)
    have hx := chargedLength_replace p.layout oldSites charged (u.part a) (hc a) (nets a) (sites a)
    change chargedLength ((p.layout.cut (u.part a)).sew (nets a)) (Sum.elim oldSites (sites a))
      (profileCharges p.layout (u.part a) (nets a) charged) ≤ _ at h'
    linarith only [hx, h']
  unfold combinedLength
  rw [u.chargedLength_parallel oldSites nets sites charged hc]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  linarith only [ht]

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles
section
/-!
# The common matched ordinals and actual seed bundles

A matched physical cable is exactly one prefix of an old cable in the seed's
permuted bin. Concatenate the pieces by their old cable names. At both
terminals the resulting word uses the same ordinal in the same pool prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Direction field in a physical band name, used only on selected prefixes. -/
def direction (b : Band D) : Fin D := b.elim 0 Prod.fst

/-- Select exactly the matched prefixes in the seed's `D` permuted bins. -/
noncomputable def partition : AddressPartition (layout N bin perm m) A where
  part a := Finset.univ.filter fun c =>
    c.2 = some (direction c.2, true) ∧ bin c.1 = some (perm (direction c.2) a)
  unique := by
    intro a b c h₁ h₂
    have h := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
    exact (perm (direction c.2)).injective (Option.some.inj h)

/-- Every selected old cable belongs to the correct permuted bin. -/
theorem bin_selected {a : A} (e : ↥((partition N bin perm m).part a)) :
    bin e.val.1 = some (perm (direction e.val.2) a) := (Finset.mem_filter.mp e.property).2.2

private abbrev AxisEdges (a : A) (d : Fin D) :=
  {e : ↥((partition N bin perm m).part a) // direction e.val.2 = d}

private noncomputable def selectedEquiv (a : A) (d : Fin D) :
    {e : N.Edge // bin e = some (perm d a)} ≃ AxisEdges N bin perm m a d where
  toFun e := ⟨⟨(e.val, some (d,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, e.property⟩⟩, rfl⟩
  invFun e := ⟨e.val.val.1, (bin_selected N bin perm m e.val).trans (by rw [e.property])⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.val.val.1, some (d,true)) = e.val.val
    refine Prod.ext (by rfl) ?_
    have h := (Finset.mem_filter.mp e.val.property).2.1
    rw [e.property] at h
    exact h.symm

private noncomputable def oldPrefix (a : A) (d : Fin D) :
    (Σ e : {c : N.Edge // bin c = some (perm d a)},
      N.BandBits (label N bin perm m) e.val (some (d,true))) ≃
    {t : BinBits N bin (perm d a) // label N bin perm m t.1.val t.2 = some (d,true)} where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def orderedPrefix (a : A) (d : Fin D) :
    (Σ e : {e : N.Edge // bin e = some (perm d a)},
      Fin ((layout N bin perm m).width (e.val, some (d,true)))) ≃ Fin (blocks N bin perm m a * m) := by
  let c := perm d a
  let toBits := Equiv.sigmaCongrRight fun (e : {c' : N.Edge // bin c' = some c}) =>
    (N.bandOrder (label N bin perm m) e.val (some (d,true))).toEquiv
  let toRank := (rank N bin c).subtypeEquiv (p := fun t =>
      label N bin perm m t.1.val t.2 = some (d,true))
    (q := fun k => poolLabel (count N bin c / D) (take N bin perm m c) k.val = some (d,true))
    fun t => by rw [label_at N bin perm m t.1 t.2]
  let toPrefix := prefixOrder (take_le N bin perm m c)
    (Nat.mul_div_le (count N bin c) D) d
  exact toBits.trans ((oldPrefix N bin perm m a d).trans (toRank.trans
    (toPrefix.trans (finCongr (by simp [take, c, common])))))

/-- The matched prefix of an actual old cable, regarded as a selected interval in this direction. -/
noncomputable def prefixEdge (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)}) :
    {z : ↥((partition N bin perm m).part a) // direction z.val.2 = d} :=
  selectedEquiv N bin perm m a d e

/-- One seed's bundle, with the common integer prefix ordinal used at both ends. -/
noncomputable def bundle (positive : N.Edge → Bool) (a : A) :
    Bundle (layout N bin perm m) ((partition N bin perm m).part a) (blocks N bin perm m a * m) where
  axis e := direction e.val.2
  positive e := positive e.val.1
  order d :=
    let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
    (Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)).symm.trans
      (orderedPrefix N bin perm m a d)

/-- At a matched prefix the joint terminal reads the old sorted bit ordinal minus the pool start. -/
theorem bundle_order_rank (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (rank N bin (perm d a) ⟨e, (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val⟩).val -
        d.val * (count N bin (perm d a) / D) := by
  let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
  let push := Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)
  change (orderedPrefix N bin perm m a d (push.symm (push ⟨e,k⟩))).val = _
  rw [push.symm_apply_apply]
  unfold orderedPrefix
  rfl

/-- Charged length selected by all seeds equals the sum of their matched bit counts times lengths. -/
theorem selectedLength_eq [Fintype A] {H : Type*} [PseudoMetricSpace H]
    (place : N.Site → H) (length : A → ℝ)
    (hℓ : ∀ e c, bin e = some c → dist (place (N.src e)) (place (N.dst e)) = length c)
    (hperm : ∀ d a, length (perm d a) = length a) :
    Epoch.selectedLength (layout N bin perm m) place (partition N bin perm m).selected =
      ∑ a, length a * Epoch.pooledBits m (fun d : Fin D => count N bin (perm d a)) := by
  let t := partition N bin perm m
  let L := layout N bin perm m
  let weight := fun e : ↥t.selected =>
    (L.width e.val : ℝ) * dist (place (L.src e.val)) (place (L.dst e.val))
  change (∑ e : ↥t.selected, weight e) = _
  rw [← t.edgeIndex.sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have hdist (e : ↥(t.part a)) :
      dist (place (L.src e.val)) (place (L.dst e.val)) = length a :=
    (hℓ _ _ (bin_selected N bin perm m e)).trans (hperm _ _)
  change (∑ e : ↥(t.part a), (L.width e.val : ℝ) *
    dist (place (L.src e.val)) (place (L.dst e.val))) = _
  simp_rw [hdist]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pooledBits_eq]
  rw [(bundle N bin perm m (fun _ => true) a).totalWidth]
  exact mul_comm _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end
