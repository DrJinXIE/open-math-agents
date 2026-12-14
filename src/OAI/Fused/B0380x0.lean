-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0197x0
import OAI.Fused.B0211
import OAI.Fused.B0361a
import OAI.Computability.BorderVNP.PackedHistoryDenseStep
import OAI.Fused.B0290
import OAI.Computability.BorderVNP.ShortenDenseMeasurements
import OAI.Fused.B0107x0
import OAI.Fused.B0270x6
import OAI.Computability.BorderVNP.ShortenDenseCatalog
import OAI.Fused.B0271x0
import OAI.Fused.B0286x10
import OAI.Fused.B0354
import OAI.Fused.B0367x2
import OAI.Fused.B0360
import OAI.Fused.B0299x2

-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedCharges
section
/-! # Cumulative local resource charges of a chosen physical histogram

At a retained site we keep its prior syntax and private payload once and
reserve a slab for its old incident cable words and external ports. The
band ties use one equality per distinct live hook or retained cable at each
incident site. At a seed site we charge its frozen guard and box syntax, its
one-copy private table, and its multiplicity-dependent bank and visits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed contribution of a complete seed packet, its stored one-copy table,
its public record syntax and its resolved one-copy factor sweep. -/
noncomputable def staticLoad (first : Fin D × Bool) (v : TemplateSite e) :=
  wordCount e first v + guardNodes e first v + stored e v + sweepNodes e v

private noncomputable def templateBound := ∑ u : Fin D × Bool, ∑ v : TemplateSite e, staticLoad e u v

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

/-- Fixed per-epoch multiplier for all guard, table, staging and visit costs.
It is chosen before the field-valued packs, selected profile and tile test. -/
noncomputable def loadMultiplier := 1 + 1100 + templateBound e + (1 + BankCharges.bound e)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Only the retained and hook wires are joined to the prior or gathered bank.
On a cut self-loop the old table reads its source hook. The fixed profile-internal
cables already have ties in their frozen packets. -/
def gathered : (G e p bin perm positive first q).Site → (G e p bin perm positive first q).Edge → Prop
  | .inl old, .inl (.inr c) => p.layout.src c.val.1 ≠ old
  | _, .inl _ | _, .inr (.inl _) => True
  | _, .inr (.inr _) => False

/-- Every retained site inherits its previous static metadata once. Every
new site contributes its fixed table and packet. The tie allowance covers
one public equality guard and its serialized fields. -/
noncomputable def nextPrior (prior : p.layout.Site → ℕ) (v : (G e p bin perm positive first q).Site) :=
  Sum.elim prior (fun z : Σ _ : A, TemplateSite e => staticLoad e first z.2) v +
    1100 * tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q v) v

/-- Actual cumulative payload allowance. The prior site's area is carried
once. Its old cable and port words are staged once, and a new site's rectangular
bank and its expanded paid visits are charged at the selected multiplicity. -/
noncomputable def nextPayload (payload : p.layout.Site → ℕ) : (G e p bin perm positive first q).Site → ℕ
  | .inl old => payload old + (incidentWidth p.layout old + portWidth p.layout old)
  | .inr ⟨a,v⟩ => volume e (blocks p.layout bin perm m a) (q a).val v

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedTieCount
section
/-! # Exact tie count at an inherited site of a selected crossing

Old incident cable–band pairs are in bijection with the live successor wires
read by the old table. A cut self-loop uses its source hook. Every attached
external port contributes one additional tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev selected := (partition p.layout bin perm m).selected

/-- The live wire IDs tied to the inherited slab at this old site. -/
abbrev TiedWires := {c : (L e p bin perm positive first q).Edge //
  gathered e p bin perm positive first q (.inl v) c ∧
    ((L e p bin perm positive first q).src c = .inl v ∨ (L e p bin perm positive first q).dst c = .inl v)}

private noncomputable def toTie (z : Incident p.layout v × Band D) :
    TiedWires e p bin perm positive first q v :=
  let wire := oldBandWire e p bin perm positive first q v z.1 z.2
  ⟨wire.val,by
    dsimp only [wire]
    unfold oldBandWire
    split
    · split
      · exact trivial
      · assumption
    · exact trivial,wire.property⟩

/-- Every distinct old cable–band pair names exactly one tied physical successor
wire at this site, including empty bands and the source side of a cut loop. -/
noncomputable def tiedWiresEquiv : (Incident p.layout v × Band D) ≃ TiedWires e p bin perm positive first q v := by
  apply Equiv.ofBijective (toTie e p bin perm positive first q v)
  constructor
  · intro s t h
    apply oldBandWire_injective e p bin perm positive first q v
    exact Subtype.ext (congrArg (fun z : TiedWires e p bin perm positive first q v => z.val) h)
  · rintro ⟨wire,hok,hat⟩
    rcases wire with (c | c) | c | z
    · have hs : p.layout.src c.val.1 = v := by
        rcases hat with hs | hd
        · exact Sum.inl.inj hs
        · cases hd
      refine ⟨(⟨c.val.1,Or.inl hs⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_left hs]
      rfl
    · have hd : p.layout.dst c.val.1 = v := by
        rcases hat with hd | h
        · exact Sum.inl.inj hd
        · cases h
      have hs : p.layout.src c.val.1 ≠ v := hok
      refine ⟨(⟨c.val.1,Or.inr hd⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_right hs]
      rfl
    · have hinc : p.layout.src c.val.1 = v ∨ p.layout.dst c.val.1 = v :=
        hat.imp Sum.inl.inj Sum.inl.inj
      refine ⟨(⟨c.val.1,hinc⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∉ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_right hmem]
      rfl
    · exact False.elim hok

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseProgram
section
/-! # Adaptive physical histories with sorting before every cut

The system performs the actual dense-input step on every selected child
tuple. Saving the result under new sparse names is a distinct operation.
The tensor sum below retains the public histogram enumeration of this
two-sided use of stable cable rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Shortening.Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    (e : PaidIdentity K D m)
    (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- The physical choice type at a node, before storage in the adaptive state. -/
def Choice (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) := s.Index e

/-- The attained physical output before it is saved in the next state. -/
noncomputable def physicalOutput (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (hist : Choice (B := B) e view i c s) :
    PlacedPack D (Port k P (i.val+1)) (width bits k (i.val+1)) K I (depth (i.val+1)) :=
  s.result e hist

/-- A finite-height state machine with dependent branch indices and a certified save. -/
structure StateProgram (A : ℕ → Type*) (k b : ℕ)
    (Action : ∀ (i : Fin b), (Fin k → A i.val) → Type*)
    (Index : ∀ i c, Action i c → Type*)
    (Saved : ∀ i c s, Index i c s → A (i.val+1) → Prop) where
  /-- The public operation for the given tuple of actual child states. -/
  stage : ∀ i c, Action i c
  /-- New state of each attained branch. -/
  advance : ∀ i c, Index i c (stage i c) → A (i.val+1)
  /-- Physical storage correctness on that branch. -/
  sound : ∀ i c q, Saved i c (stage i c) q (advance i c q)

/-- A stored pack has the tensor, charged length, and concentration of the actual output. -/
def Saved (i : Fin b) (c : Fin k → A i.val)
    (s : Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
    (q : Choice (B := B) e view i c s) (x : A (i.val+1)) : Prop :=
  let y := physicalOutput (B := B) e view i c s q
  (∀ a, (view (i.val+1) x).pack.tensor a = y.pack.tensor a) ∧
    (view (i.val+1) x).length = y.length ∧ (view (i.val+1) x).concentration = y.concentration

/-- The finite-height adaptive state machine for physical cuts after input normalization. -/
abbrev Program := StateProgram A k b
  (fun (i : Fin b) (c : Fin k → A i.val) => Stage m (B i) (depth (i.val+1)) (fun a => view i.val (c a)))
  (Choice (B := B) e view) (Saved (B := B) e view)

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The saved state retains the physical successor tensor pointwise. -/
theorem tensor (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    ∀ x, (view (i.val+1) (F.advance i c q)).pack.tensor x = ((F.stage i c).result e q).pack.tensor x :=
  (F.sound i c q).1

/-- The saved state retains the physical successor's charged length. -/
theorem length (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).length = ((F.stage i c).result e q).length :=
  (F.sound i c q).2.1

/-- The saved state retains the physical successor's midpoint concentration. -/
theorem concentration (i : Fin b) (c : Fin k → A i.val) (q : Choice (B := B) e view i c (F.stage i c)) :
    (view (i.val+1) (F.advance i c q)).concentration = ((F.stage i c).result e q).concentration :=
  (F.sound i c q).2.2

/-- Adaptive state transitions enumerate exactly the dense-input crossing choices. -/
noncomputable def system : System k b A where
  choose j hj c := ⟨(F.stage ⟨j,hj⟩ c).Index e,inferInstance,F.advance ⟨j,hj⟩ c⟩

/-- The step identity and the actual storage adapter prove the adaptive tensor invariant. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro j hj c x
  let i : Fin b := ⟨j,hj⟩
  apply ((F.stage i c).tensor_sum e x).trans
  exact Finset.sum_congr (congrArg (@Finset.univ ((F.stage i c).Index e)) (Subsingleton.elim _ _))
    fun q _ => (F.tensor i c q x).symm

/-- Reconstructing and summing every adaptive histogram on the sorted layouts computes
the tensor product of the original leaves with their original free ports. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Concrete sorted-layout program with an additional dense save of each attained output.
The second sort is purely a storage reindexing and does not change the first allocation. -/
noncomputable def ofDenseClosed
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (stage : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      Stage m (B i) (depth (i.val+1)) (fun a => (c a).val))
    (capacity : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val), (stage i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      ((stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val) (q : (stage i c).Index e),
      good (i.val+1) (((stage i c).result e q).dense (number i c q))) :
    Program (B := B) e (fun n (a : Adaptive.Program.Prepared good n) => a.val) where
  stage := stage
  advance i c q := ⟨((stage i c).result e q).dense (number i c q),closed i c q⟩
  sound i c q := ⟨((stage i c).result e q).dense_tensor (number i c q),
    ((stage i c).result e q).dense_length (number i c q),
    ((stage i c).result e q).dense_concentration (number i c q)⟩

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseCodec
section
/-! # Actual public histogram words on the sorted adaptive layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Packing BankCircuit Shortening Shortening.Adaptive Physical
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view) {w : ℕ → ℕ}

/-- Every sorted interval allocator can represent its matched block count in its public word. -/
def Fits (w : ℕ → ℕ) : Prop := ∀ i c a, (F.stage i c).matched a < 2^w i.val

/-- Counts measured before stable sorting suffice for the same word room. -/
theorem fits_of_counts (hm : 0 < m) (room : ∀ i c a, SeedIntervals.count
    (raw (fun j => view i.val (c j))).layout (F.stage i c).bin a < 2^w i.val) : F.Fits w := by
  intro i c a
  rw [Stage.matched_eq]
  exact (CombiningStep.blocks_le_donor _ _ _ hm a).trans_lt (room i c _)

/-- An accepted histogram on the sorted physical source names precisely one attained term. -/
noncomputable def indices (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) :
    {u : HistogramBits e (A := Seed I B depth i) (w i.val) // Accepted e (F.stage i c).matched u} ≃
      (F.system.choose i.val i.isLt c).Index :=
  branches e (F.stage i c).matched (room i c)

/-- The fixed-slot local encoder of the dense-before-cut system. -/
noncomputable def codec (room : F.Fits w) : Codec F.system (Pin I B depth e.count w) where
  word j h c q := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm
    ((F.indices room ⟨j,h⟩ c).symm q).val
  injective j h c := (fields (B := B) (depth := depth) (I := I) (e := e) w ⟨j,h⟩).symm.injective.comp
    (Subtype.val_injective.comp (F.indices room ⟨j,h⟩ c).symm.injective)

/-- The static encoded count at every seed and identity term is the physical count used
by the selected replacement. This equality drives every successor serializer. -/
theorem word_count (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val)
    (q : (F.system.choose i.val i.isLt c).Index) (a : Seed I B depth i) (t : Fin e.count) :
    (q a).val t = ParseBatchSort.value (fields (e := e) w i ((F.codec room).word i.val i.isLt c q) a t) := by
  let E := F.indices room i c
  let u := E.symm q
  have hq := branches_count e (F.stage i c).matched (room i c) u a t
  change (E u a).val t = _ at hq
  rw [show E u = q from E.apply_symm_apply q] at hq
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  change (q a).val t = ParseBatchSort.value (f (f.symm u.val) a t)
  rwa [f.apply_symm_apply]

/-- The exact image of the public count encoder is the predicate tested by the physical
bank circuit after the disjoint input cable rows are sorted. -/
theorem word_image (room : F.Fits w) (i : Fin b) (c : Fin k → A i.val) (g : Pin I B depth e.count w i.val → Bool) :
    (∃ q, g = (F.codec room).word i.val i.isLt c q) ↔
      Accepted e (F.stage i c).matched (fields (e := e) w i g) := by
  let E := F.indices room i c
  let f := fields (e := e) (B := B) (depth := depth) (I := I) w i
  constructor
  · rintro ⟨q,rfl⟩
    change Accepted e (F.stage i c).matched (f (f.symm (E.symm q).val))
    rw [f.apply_symm_apply]
    exact (E.symm q).property
  · intro h
    let u : {v // Accepted e (F.stage i c).matched v} := ⟨f g,h⟩
    refine ⟨E u,?_⟩
    change g = f.symm (E.symm (E u)).val
    rw [E.symm_apply_apply]
    exact (f.symm_apply_apply g).symm

/-- Local correctness of a checked physical pass is reduced to its real bank guard and
its physical row representation under the matching count values. No equality of layouts
from different interval orders is required. -/
theorem checked_local {W : ℕ → Type} [∀ j, Fintype (W j)] (room : F.Fits w)
    (rep : Represents A W) (steps : Steps k b W (Pin I B depth e.count w))
    (guard : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool), (∀ j, rep i.val (y j) (c j)) →
      ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) (.inr ()) = true ↔
        Accepted e (F.stage i c).matched (fields (e := e) w i g)))
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (y : Fin k → W i.val → Bool)
      (g : Pin I B depth e.count w i.val → Bool) (q : (F.stage i c).Index e),
      (∀ j, rep i.val (y j) (c j)) →
      (∀ a t, (q a).val t = ParseBatchSort.value (fields (e := e) w i g a t)) →
      rep (i.val+1) ((steps i.val i.isLt).eval (Sum.elim (fun p => y p.1 p.2) g) ∘ Sum.inl)
        (F.advance i c q)) :
    LocalCorrect (F.codec room) rep steps where
  valid j h c y g hy := (guard ⟨j,h⟩ c y g hy).trans (F.word_image room ⟨j,h⟩ c g).symm
  next j h c y g q hy he := by
    subst g
    exact rows ⟨j,h⟩ c y _ q hy (F.word_count room ⟨j,h⟩ c q)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseEpoch
section
/-!
# The quantitative epoch for stable-order input sorting and physical storage

These are the actual histories of the publicly ordered allocator. Both
coordinates are taken on its true output networks, and the error term
uses the concentrations of those histories' K predecessor networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Filter Topology Shortening Adaptive PlacedStep
open scoped Classical

universe u

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

namespace Program

variable (F : Program (B := B) e view)

/-- Physical length and concentration on the exact normalized histories. -/
noncomputable def batch : Batch k :=
  F.system.batch (fun j p => (view j p).length) (fun j p => (view j p).concentration)

/-- Each measured sorted child tuple and its actual saved histogram satisfy
the stage inequalities on the same node used in the tensor expansion. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.stage i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.stage i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.stage i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := Stage.measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.stage i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteHistory
section
/-!
# Exact terminal histograms after dense storage

A normalized program returns the publicly stored layout, with the same
external ports and valued tensor as the attained sorted crossing. Its
terminal history directly enumerates these stored networks. When storage
is a dense reindexing, their tracked midpoints remain canonical.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Adaptive
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}

omit [NeZero D] [Field K] in
/-- Saving the output in its sparse public slots preserves the canonical midpoint convention. -/
theorem canonical_dense {d rows : ℕ} (p : PlacedPack D P bits K I d)
    (slot : p.pack.layout.Edge ↪ Fin rows) (hc : p.canonical) : (p.dense slot).canonical := by
  intro e
  obtain ⟨x,rfl⟩ := (Names.denseSlot p.pack.layout slot).surjective e
  rw [(p.dense_marks slot x).2,(p.dense_endpoints slot x).1,(p.dense_endpoints slot x).2]
  exact hc x

namespace Program

variable (F : Program (B := B) e view)

/-- Histograms attained above this actual tuple of publicly ordered leaves. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- The terminal public state and its site placement, after the actual dense save. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (i : F.Hist flat) :=
  view b ((F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term i))

/-- All attained terminal layouts, flattened on the public free labels, preserve the full input tensor. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (x : Ports fun z : Fin (k^b) × P => bits z.2) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor x =
      ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x :=
  F.system.tensor_flatHistories _ F.exact b le_rfl flat x

/-- A positive-stage saved state obtained by reindexing the selected sorted output
has the canonical midpoint used in the final rounded-width theorem. -/
theorem saved_canonical
    (slots : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      Σ r : ℕ, ((F.stage j c).result e q).pack.layout.Edge ↪ Fin r)
    (store : ∀ j c q, view (j.val+1) (F.advance j c q) =
      ((F.stage j c).result e q).dense (slots j c q).2)
    (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e) :
    (view (j.val+1) (F.advance j c q)).canonical := by
  exact (congrArg PlacedPack.canonical (store j c q)).mpr (canonical_dense _ _ (fun _ => rfl))

/-- Every attained final history has its canonical geometric midpoint if the last
state was saved by reindexing its true sorted profile. -/
theorem terminal_canonical (hb : 0 < b)
    (store : ∀ (j : Fin b) (c : Fin k → A j.val) (q : (F.stage j c).Index e),
      (view (j.val+1) (F.advance j c q)).canonical)
    (flat : Fin (k^b) → A 0) (i : F.Hist flat) : (F.terminal flat i).canonical := by
  cases b with
  | zero => omega
  | succ j =>
    let z := (F.system.histories (j+1) le_rfl (leavesEquiv k (A 0) (j+1) flat)).term i
    exact store ⟨j,z.2.1.down⟩ (fun a => (F.system.layer j).state (z.1 a)) z.2.2

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteCalibration
section
/-!
# Site potential and exact flat tensor on the publicly sorted histories

Calibrate the number of rounds before selecting their finite catalogs, and
the common fan-in after the catalogs and final motion multiplier are fixed.
The conclusion applies to any specified family of valid final site motions
on these very terminal networks. It can therefore use the motions computed
by the public rounding circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing Catalog Filter
open scoped Classical Topology
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- The site-to-site quantitative calibration on the dense public program.
Its width coefficient and initial move budget precede the height. Its error,
potential weight and fan-in follow the finite per-stage and final motion
constants. The bound uses the actual leaf maximum on the given input tuple. -/
theorem site_calibration (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν > (0:ℝ), ∃ H > (0:ℝ), ∀ L A : ℝ, 0 ≤ L → 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (B : Fin b → Type) [∀ i, Fintype (B i)]
      (u v : Fin b → ℝ) (Cout : ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cout →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view) (V : ℝ), 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (u i) (v i))) →
      ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
        {d cap : ℕ} (out : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) d L A Cout cap),
        (∀ i, (out i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun j => (sites j).routes.potential weight)/2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  obtain ⟨ν,hν,H,hH,cal⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,H,hH,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,coeff⟩ := cal L A hL hA
  refine ⟨b,hb,?_⟩
  intro δ hδ B finite u v Cout hu hv hout
  obtain ⟨weight,hw,E,hE,late⟩ := coeff B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k hk
  obtain ⟨hk,bound⟩ := hk
  refine ⟨hk,?_⟩
  intro P fp bits states depth view F V hV tiles measured flat sites d cap out
  let M := maximumLeaf hk id (fun j => (sites j).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)
  have initial (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL hw (leaf_le_maximum hk id (fun j => (sites j).routes.potential weight) i)).2
  have est := bound depth view F M V hM hV tiles measured (leavesEquiv k (states 0) b flat)
    (allLeaves_of_flat _ b flat initial)
  refine ⟨?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (out i).width_le (mul_le_mul_of_nonneg_left (out i).concentration_le hw.le)).trans_eq
    (by rw [mul_assoc]; rfl)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseTemplates
section
/-!
# Prepared geometry on the stable public cable order

Every possible sparse row embedding names the merged input before interval
allocation. A prepared stage returns its actual matched crossing, including
the given row capacity and names. The next relative catalog also survives
reindexing the attained output by the public storage directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {I P : Type} [Fintype I] {bits : P → ℕ} {e : PaidIdentity K D m}

/-- Finite geometric constants and motion tables at one publicly sorted stage. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Relative bin names inside one tile. -/
  Bin : Type
  /-- All such names have a fixed finite enumeration. -/
  [finite : Fintype Bin]
  /-- The uniformly valid next list of relative sites. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Hecke word cutoff for this round. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- Bound for the normalized ideal bin mean. -/
  meanFactor : ℝ
  /-- Bound for the chosen whole-pack motion deviation. -/
  motionFactor : ℝ
  /-- Both quantitative coefficients are nonnegative. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize the stage on any actual ordered input, with closure on every histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)), (∀ i, PlacedAt S hCap (child i)) →
    ∀ (rows : ℕ) (slot : (raw child).layout.Edge ↪ Fin rows),
      ∃ s : Stage m Bin d child, s.rowCount = rows ∧ (∀ x, (s.slot x).val = (slot x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν meanFactor motionFactor) ∧
        ∀ q : s.Index e, PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ}

/-- Ordered sequence of preparations, fixed before the fan-in and absolute level. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  Adaptive.PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- Cover level at stage j, including the final site-rounding drop. -/
def depth (last high j : ℕ) :=
  let word := fun i => (path.pattern i).word
  Adaptive.Levels.level word (high - Adaptive.Levels.totalDrop word last) last j

/-- A sufficient uniform starting depth for all rounds. -/
def threshold (last lastFloor : ℕ) :=
  Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last + (lastFloor + ∑ i, (path.pattern i).floor)

/-- The physical states, each accompanied by its prepared geometric validity. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j) //
    PlacedAt (path.catalog j) hCap p}

end StagePath

variable {d : ℕ} (p : PlacedPack D P bits K I d)

omit [NeZero D] [Field K] in
/-- Reindexing all cables at their public stored row preserves the geometric
input predicate, including every distinct charged midpoint and the common cap. -/
theorem placedAt_dense {S : Finset (HyperbolicHost I)} (hp : PlacedAt S hCap p)
    {rows : ℕ} (slot : p.pack.layout.Edge ↪ Fin rows) : PlacedAt S hCap (p.dense slot) := by
  let f := Names.denseSlot p.pack.layout slot
  refine ⟨hp.sites,?_,?_⟩
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := (p.dense_marks slot x).1
    rw [hs.1,hs.2]
    exact hp.short x (ha ▸ he)
  · intro e he
    obtain ⟨x,rfl⟩ := f.surjective e
    have hs := p.dense_endpoints slot x
    have ha := p.dense_marks slot x
    obtain ⟨hc,hne⟩ := ((p.dense slot).active_iff _).mp he
    rw [hs.1,hs.2] at hne
    rw [ha.2,hs.1,hs.2]
    exact hp.midpoint x ((p.active_iff x).mpr ⟨ha.1 ▸ hc,hne⟩)

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDensePath
section
/-!
# Installing a prepared program on the requested public row names

The input and saved-output directories supply their stable sparse row slots.
Any certificate carried by the selected measured stage, such as its exact
frame samples or a physical record bound, remains attached to that stage in
the program. All stored successor networks are the dense reindexing of the
particular profile reached in that public row order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Shortening Packing Catalog
open scoped Classical

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {hCap hSaving ν : ℝ} {e : PaidIdentity K D m}

/-- A sparse public cable directory records the entire slot rectangle and the
stable occupied row of every real cable, including zero-width cables. -/
structure CableSlots {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) where
  /-- Total number of rows, including padding. -/
  rows : ℕ
  /-- The occupied row of each real cable. -/
  number : p.layout.Edge ↪ Fin rows

/-- Canonical finite slots when an external consumer does not prescribe a directory. -/
noncomputable def CableSlots.all {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (p : Pack D P bits K) : CableSlots p :=
  ⟨Fintype.card p.layout.Edge,(Fintype.equivFin _).toEmbedding⟩

variable {S : Finset (HyperbolicHost I)}

/-- Move from the calculated input level of a stage to the level in its schedule. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (he : old = next+2*t.word) (hf : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hc : ∀ i, PlacedAt S hCap (child i))
    (dir : CableSlots (raw child)) :
    ∃ s : Stage m t.Bin next child, s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hf hk child hc dir.rows dir.number

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)
variable (before : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
  CableSlots (raw (fun j => (c j).val)))
variable (after : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val)
  (s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val))
  (q : s.Index e), CableSlots (s.result e q).pack)

/-- A program on the prepared levels and relative states of this exact path. -/
abbrev ProgramAt (P : Type) (bits : P → ℕ) (k last high : ℕ) :=
  Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)

set_option maxHeartbeats 1200000 in
/-- Install each selected measured stage along with any additional local
certificate. This chooses the stable input and storage directories before
reading the corresponding profile index. -/
theorem exists_program_with (hk : 0 < k)
    (cert : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val) → Prop)
    (choose : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : Stage m (path.pattern i).Bin (path.depth last high (i.val+1)) (fun j => (c j).val),
        s.rowCount = (before i c).rows ∧ (∀ x, (s.slot x).val = ((before i c).number x).val) ∧
        Nonempty (Stage.Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        cert i c s ∧ ∀ q : s.Index e, PlacedAt (path.pattern i).nextSites hCap (s.result e q)) :
    ∃ F : path.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, cert i c (F.stage i c)) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  choose s cap slot M extra closed using choose
  let good := fun j (p : PlacedPack D (Adaptive.Port k P j) (Adaptive.width bits k j) K I (path.depth last high j)) =>
    PlacedAt (path.catalog j) hCap p
  let size := fun i c q => (after i c (s i c) q).rows
  let number := fun i c q => (after i c (s i c) q).number
  have hc (i : Fin b) (c : Fin k → path.State P bits k last high i.val) (q : (s i c).Index e) :
      good (i.val+1) (((s i c).result e q).dense (number i c q)) := by
    change PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact placedAt_dense _ (closed i c q) _
  exact ⟨Program.ofDenseClosed good s size number hc,fun i c => ⟨cap i c,slot i c⟩,M,extra,fun _ _ _ => rfl⟩

/-- A sufficient starting threshold supplies the calculated stage depths,
including the final site motion. -/
theorem levels_at_start (lastFloor : ℕ) (hh : path.threshold last lastFloor ≤ high) :
    path.depth last high 0 = high ∧
      lastFloor ≤ high - Adaptive.Levels.totalDrop (fun i => (path.pattern i).word) last ∧
      (∀ i : Fin b, (path.pattern i).floor ≤ path.depth last high (i.val+1)) ∧
      (∀ j, Fintype.card (I → Deck (path.depth last high j+1)) ≤ Fintype.card (I → Deck (high+1))) := by
  let w := fun i => (path.pattern i).word
  let l := high - Adaptive.Levels.totalDrop w last
  obtain ⟨hs,hl,hf⟩ := Adaptive.Levels.of_start w last lastFloor (fun i => (path.pattern i).floor) hh
  exact ⟨hs,hl,hf,fun j => (Adaptive.Levels.tiles_le_start w I l last j).trans_eq
    (congrArg (fun v => Fintype.card (I → Deck (v+1))) hs)⟩

end StagePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteInputs
section
/-!
# Initial site routes and terminal catalogs for publicly sorted epochs

The zero-stage state subdivides the given site route with its original
valued pack. Terminal catalog membership comes from the actually stored
successor, including the dense ordering of its saved cable directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.StagePath

open Crossing Cover Epoch Round Shortening Catalog Packing
open scoped Classical

variable {I : Type} [Fintype I] {D m b : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {h H ν L : ℝ} (path : StagePath b e I h H ν)

/-- Each flat leaf of the sorted program starts at the given input pack and
site routes, with their exact original potential. -/
theorem initial_leaves (hh : 0 < h) :
    ∃ floor : ℕ, ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (w : ℝ) last high,
    path.depth last high 0 = high → floor ≤ high+1 →
    path.catalog 0 = SiteRoutes.startingSites I L h →
    ∀ (input : Fin (k^b) → Pack D P bits K) (routes : ∀ i, SiteRoutes (input i) I high L),
      ∃ flat : Fin (k^b) → path.State P bits k last high 0,
      ∃ initial : ∀ i, InitialSites (flat i).val L hh,
        (∀ i, (initial i).pack = input i) ∧ (∀ i, (initial i).routes.potential w = (routes i).potential w) ∧
        ∀ i, HEq (initial i).routes (routes i) := by
  obtain ⟨floor,init⟩ := SiteRoutes.initial_placedAt (L := L) I hh
  refine ⟨floor,?_⟩
  intro k P bits w last high hstart hfloor hc input routes
  let before := path.depth last high 0
  let r (i) : SiteRoutes (input i) I before L := Adaptive.reindexRoutes hstart.symm (routes i)
  let f (i) : path.State P bits k last high 0 := ⟨(r i).initialPlacedPack hh,by
    rw [hc]
    exact init before (hfloor.trans_eq (congrArg (·+1) hstart.symm)) (r i)⟩
  exact ⟨f,fun i => ⟨input i,r i,rfl⟩,fun _ => rfl,fun i => Adaptive.reindexRoutes_potential _ _ w,
    fun i => Adaptive.reindexRoutes_heq _ _⟩

/-- The same finite segment catalog covers every attained stored terminal
state, uniformly before fan-in, absolute levels, input packs and histograms. -/
theorem terminal_catalog (hh : 2*h ≤ 1/4) :
    ∃ V : Set (SegmentType I), V.Finite ∧
      ∀ {k : ℕ} {P : Type} {bits : P → ℕ} (last high : ℕ)
        (F : path.ProgramAt P bits k last high)
        (flat : Fin (k^b) → path.State P bits k last high 0) (i : F.Hist flat),
        FitsCatalog (F.terminal flat i) V (1/4) := by
  obtain ⟨V,hV,h⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  refine ⟨V,hV,?_⟩
  intro k P bits last high F flat i
  let z := (F.system.histories b le_rfl (Adaptive.leavesEquiv k (path.State P bits k last high 0) b flat)).term i
  let state := (F.system.layer b).state z
  change FitsCatalog state.val V (1/4)
  intro c
  obtain ⟨act,distinct⟩ := (state.val.active_iff c.val).mp c.property
  have short := state.property.short _ act
  exact ⟨short.trans hh,h _ _ _ (state.property.sites _) (state.property.sites _) distinct short⟩

end PackedHistoryCircuit.Normalized.StagePath

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRouted
section
/-! # The complete native transmission and private tapes of a routed cube

The received data includes one checked declaration and the selector prefix
and crossing suffix of every strict row. Those prefixes fix the tuple of
selectors, hence also its greedy owners and the lengths of all their private
tapes. Every accepted collection of words has one routed physical assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The three physically observable components of a routed execution. -/
@[ext] structure Words (n d : ℕ) (Team : Type*) where
  /-- Public grouping coordinate and all claimed directional widths. -/
  declaration : LengthDeclaration n d
  /-- Each entire shared raw list, including its selector prefix. -/
  shared : Symbols d → List Bool
  /-- The private chronological bits of each executing team. -/
  tapes : Team → List Bool

/-- The true public lengths and least minimizing grouping coordinate of this selector tuple. -/
def trueDeclaration (b s : ℕ) (u : Packet n d blocks → Selector n K h) : LengthDeclaration n d :=
  (chosen b s u,subtotals itemRow (crossCount b s u) (chosen b s u))

/-- Encoding the full declaration, selector-bearing shared transmission and
all chronological team tapes of one routed assignment. -/
noncomputable def encode (q : NativeAssignments.Routed (b := b) (s := s) owners) : Words n d Team :=
  let i := chosen b s q.1
  let words := nativeWordsEquiv b s q.1 i (owners q.1) q.2
  ⟨trueDeclaration b s q.1,fun pair => commonSelectors q.1 i pair ++ (words.1 pair).val,
    fun t => (words.2 t).val⟩

/-- The mathematical payload read from the native declaration and full shared words. -/
def physicalShared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    DeclaredShared blocks b h K s (trueDeclaration b s q.1) :=
  ⟨⟨q.1,(passesLengths_iff ..).mpr rfl⟩,fun _ => rowCrossValue (supplies q.2) (fun z => lookup q.2 (.inl z))⟩

/-- Encoding uses exactly the physical selector and active crossing bits in every received row. -/
theorem encode_shared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).shared = sharedWords (trueDeclaration b s q.1) (physicalShared owners q) := by
  funext pair
  exact congrArg (commonSelectors q.1 (chosen b s q.1) pair ++ ·)
    ((nativeWordsEquiv_shared q.2 pair).trans (commonCrossings_eq_keys ..))

/-- Checking the widths of the private words takes place after decoding the entire selector-bearing common input. -/
structure Accepts (b s : ℕ) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (words : Words n d Team) : Prop where
  /-- Native selector bounds, row lengths and declaration checks on all shared words. -/
  common : AcceptsShared blocks b h K s words.declaration words.shared
  /-- Actual private tape lengths in the dispatcher order of the unique decoded selectors. -/
  sizes : ∀ a : DeclaredShared blocks b h K s words.declaration, sharedWords words.declaration a = words.shared →
    ∀ t, (words.tapes t).length = (teamPrivateKeys b s a.1.val words.declaration.1 (owners a.1.val) t).length

/-- Physical encoding passes the real decoder and the team-tape length checks. -/
theorem encode_accepts (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    Accepts b s owners (encode owners q) := by
  have he := encode_shared owners q
  have pass := sharedWords_accept _ (physicalShared owners q)
  constructor
  · exact he ▸ pass
  · intro a ha t
    have unique := (sharedWords_iff _ _).mp pass
    have eq := unique.unique (ha.trans he) (show sharedWords _ (physicalShared owners q) = _ from rfl)
    subst a
    exact (((nativeWordsEquiv b s q.1 (chosen b s q.1) (owners q.1)) q.2).2 t).property

private theorem native_injective : Function.Injective (encode (b := b) (s := s) owners) := by
  rintro ⟨u,f⟩ ⟨v,g⟩ eq
  have hd : trueDeclaration b s u = trueDeclaration b s v := congrArg Words.declaration eq
  have hi := congrArg Prod.fst hd
  change chosen b s u = chosen b s v at hi
  have raw := congrArg Words.shared eq
  have prefixes (pair : Symbols d) : commonSelectors u (chosen b s u) pair = commonSelectors v (chosen b s u) pair := by
    let width := rowSelectorBits n d blocks K h (chosen b s u) (Sym2.mk pair.val.1 pair.val.2)
    have left : (commonSelectors u (chosen b s u) pair).length = width := commonSelectors_length ..
    have right : (commonSelectors v (chosen b s v) pair).length = width := by rw [← hi]; exact commonSelectors_length ..
    have bits := congrArg (List.take width) (congrFun raw pair)
    change (commonSelectors u (chosen b s u) pair ++ _).take width =
      (commonSelectors v (chosen b s v) pair ++ _).take width at bits
    have take {x y : List Bool} (hx : x.length = width) : (x++y).take width = x := hx ▸ List.take_append_length
    exact (take left).symm.trans (bits.trans ((take right).trans (congrArg (fun j => commonSelectors v j pair) hi.symm)))
  have uv := commonSelectors_injective (chosen b s u) prefixes
  subst v
  congr 1
  apply (nativeWordsEquiv b s u (chosen b s u) (owners u)).injective
  apply Prod.ext
  · funext pair
    apply Subtype.ext
    exact List.append_cancel_left (congrFun raw pair)
  · funext t
    exact Subtype.ext (congrFun (congrArg Words.tapes eq) t)

/-- A valid declaration with complete native lists and arbitrary proper-length
private tapes decodes to exactly one routed assignment, with the correct
selector-dependent owners even when both sides of a row are co-owned. -/
theorem accepts_iff_existsUnique (words : Words n d Team) :
    Accepts b s owners words ↔ ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, encode owners q = words := by
  constructor
  · rcases words with ⟨decl,raw,tapes⟩
    intro ok
    obtain ⟨⟨⟨u,pass⟩,pay⟩,emit,_⟩ := (sharedWords_iff _ _).mp ok.common
    have canonical : decl = trueDeclaration b s u := (passesLengths_iff ..).mp pass
    subst decl
    let i := chosen b s u
    let cross : StrictCrossWords b s u i := fun p => rowCrossEquiv b s u i p (pay p)
    let localWords : TeamPrivateWords b s u i (owners u) :=
      fun t => ⟨tapes t,ok.sizes ⟨⟨u,pass⟩,pay⟩ emit t⟩
    let e := nativeWordsEquiv b s u i (owners u)
    let f := e.symm (cross,localWords)
    have ef : e f = (cross,localWords) := e.apply_symm_apply _
    have enc : encode owners (⟨u,f⟩ : NativeAssignments.Routed owners) =
        (⟨trueDeclaration b s u,raw,tapes⟩ : Words n d Team) := by
      apply Words.ext
      · rfl
      · funext p
        change commonSelectors u i p ++ ((e f).1 p).val = raw p
        rw [ef]
        exact congrFun emit p
      · funext t
        change ((e f).2 t).val = tapes t
        rw [ef]
    exact ⟨⟨u,f⟩,enc,fun q hq => native_injective owners (hq.trans enc.symm)⟩
  · rintro ⟨q,rfl,_⟩
    exact encode_accepts owners q

/-- Exact replacement of the routed first coordinate of the native cell evaluator
by the actual valid common transmissions and independent team tapes. -/
noncomputable def wordsEquiv (b s : ℕ) :
    NativeAssignments.Routed (b := b) (s := s) owners ≃ {z : Words n d Team // Accepts b s owners z} := by
  apply Equiv.ofBijective (fun q => ⟨encode owners q,encode_accepts owners q⟩)
  constructor
  · exact fun _ _ he => native_injective owners (congrArg Subtype.val he)
  · intro z
    obtain ⟨q,eq,_⟩ := (accepts_iff_existsUnique owners z.val).mp z.property
    exact ⟨q,Subtype.ext eq⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedDispatch
section
/-! # Reading the complete routed transmission in the native callback order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
variable (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout) (packetBase singleBase : Team → ℕ)

/-- Chronological private word consumed by the native row dispatcher for this team. -/
def dispatchWord (q : NativeAssignments.Routed (b := b) (s := s) owners) (t : Team) : List Bool :=
  TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owners q.1))
    ((bankData q.2 (packetBase t) (singleBase t)).privateTapeAt (layouts t))

/-- The raw private part of the complete encoding equals the literal physical callback tape. -/
theorem encode_tapes (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).tapes = dispatchWord owners code layouts packetBase singleBase q := by
  funext t
  exact nativeWordsEquiv_teamRows code q.2 t (layouts t) (dims t) (ids t) (packetBase t) (singleBase t)

/-- Literal observation of an execution at the common transmission and all private callback tapes. -/
def Realizes (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) : Prop :=
  trueDeclaration b s q.1 = z.declaration ∧
    sharedWords (trueDeclaration b s q.1) (physicalShared owners q) = z.shared ∧
    dispatchWord owners code layouts packetBase singleBase q = z.tapes

/-- Replacing the semantic coordinates by the exact row streams gives the same observable record. -/
theorem realizes_iff (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) :
    Realizes owners code layouts packetBase singleBase q z ↔ encode owners q = z := by
  rw [Realizes,← encode_shared owners q,← encode_tapes owners code layouts packetBase singleBase dims ids q]
  change ((encode owners q).declaration = z.declaration ∧ _) ↔ _
  exact (Words.ext_iff (x := encode owners q) (y := z)).symm

/-- There is exactly one full routed assignment realizing the native shared
transmissions and actual private callbacks of a valid collection of tapes. -/
theorem accepts_iff_unique_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) :
    Accepts b s owners z ↔ ∃! q, Realizes (b := b) (s := s) owners code layouts packetBase singleBase q z := by
  simp_rw [realizes_iff owners code layouts packetBase singleBase dims ids]
  exact accepts_iff_existsUnique owners z

/-- The inverse of the complete tape bijection gives the actual physical streams
and private callbacks and uniquely determines the routed evaluator input. -/
theorem recovered_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : {z : Words n d Team // Accepts b s owners z}) :
    let q := (wordsEquiv owners b s).symm z
    Realizes owners code layouts packetBase singleBase q z.val ∧
      ∀ q', Realizes owners code layouts packetBase singleBase q' z.val → q' = q := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have ok := (realizes_iff owners code layouts packetBase singleBase dims ids q z.val).mpr eq
  exact ⟨ok,fun q' hq' => ((accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z.val).mp
    z.property).unique hq' ok⟩

/-- A raw broadcast whose decoded coordinate and dense rows supply a valid
transmission is the canonical binary broadcast of the recovered selectors. -/
theorem recovered_broadcast (z : {z : Words n d Team // Accepts b s owners z})
    (raw : Broadcast n d (declarationCap n d blocks b h s))
    (axis : readCode _ raw.1 = z.val.declaration.1.val)
    (rows : ∀ pair j, readCode _ (raw.2 pair j) = z.val.declaration.2 pair j) :
    let q := (wordsEquiv owners b s).symm z
    raw = broadcast b s q.1 := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have decl : trueDeclaration b s q.1 = z.val.declaration := congrArg Words.declaration eq
  apply (passesBroadcast_iff ..).mp
  refine ⟨z.val.declaration.1,axis,?_⟩
  apply (passesLengths_iff ..).mpr
  change (z.val.declaration.1,fun pair j => readCode _ (raw.2 pair j)) = trueDeclaration b s q.1
  rw [decl]
  exact Prod.ext rfl (funext fun pair => funext (rows pair))

/-- A single decoded shared payload suffices to check the lengths of arbitrary
private tapes. Uniqueness of the common decoder transfers those lengths to
every possible witness in the definition of acceptance. -/
theorem accepts_of_decoded (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) : Accepts b s owners z := by
  have pass := emits ▸ sharedWords_accept z.declaration a
  refine ⟨pass,?_⟩
  intro a' emits' t
  have same := ((sharedWords_iff z.declaration z.shared).mp pass).unique emits' emits
  exact same ▸ sizes t

private theorem decoded_selector (q : NativeAssignments.Routed (b := b) (s := s) owners) {decl : LengthDeclaration n d}
    (a : DeclaredShared blocks b h K s decl) (declaration : decl = trueDeclaration b s q.1)
    (emits : sharedWords decl a = (encode owners q).shared) : a.1.val = q.1 := by
  subst decl
  have ok := sharedWords_accept _ (physicalShared owners q)
  have same := ((sharedWords_iff _ _).mp ok).unique (emits.trans (encode_shared owners q)) rfl
  exact congrArg (fun x => x.1.val) same

/-- An actual common decoder result and arbitrary proper-length private words
force exactly one complete routed assignment. Its selector tuple is precisely
the one decoded from the returned common RAM lists. -/
theorem unique_dispatch_of_decoded (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) :
    ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, q.1 = a.1.val ∧
      Realizes owners code layouts packetBase singleBase q z := by
  have ok := accepts_of_decoded owners z a emits sizes
  obtain ⟨q,real,unique⟩ := (accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z).mp ok
  have eq := (realizes_iff owners code layouts packetBase singleBase dims ids q z).mp real
  have sel := decoded_selector owners q a real.1.symm (emits.trans (congrArg Words.shared eq).symm)
  exact ⟨q,⟨sel.symm,real⟩,fun q' hq' => unique q' hq'.2⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedRawOwner
section
/-! # The registered owner on the exact routed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Scatter.Assignment

variable {n d blocks b h K s R cells : ℕ} {A : Type*} [Fintype A]
    {label : Fin cells → Label (n+1) d} {recv : A → Fin cells} {amount : A → ℕ}
    {decl : LengthDeclaration n d}

local notation3 (prettyPrint := false) "owns" =>
  greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv amount

/-- Each original cell lies in the allocated range. The native owner selected
by its decoded label is the greedy owner of the routed selector's chosen axis
when the advertised declaration is the one spelled by that route. -/
theorem fundedOwnerOfRoute {q : NativeAssignments.Routed (b:=b) (s:=s) owns}
    (matched : (Routed.encode owns q).declaration=decl) (c : Fin cells) :
    (if hc : c.val<cells then
      TeamNative.owner R (declarationWeight blocks b K h decl label recv amount) (label ⟨c.val,hc⟩ decl.1).val
     else 0).val = (owns q.1 (label c (chosen b s q.1))).val := by
  simp only [dite_eq_left c.isLt,Fin.eta]
  have same : Routed.trueDeclaration b s q.1 = decl := matched
  exact (congrArg (fun d' : LengthDeclaration n d =>
    (TeamNative.owner R (declarationWeight blocks b K h d' label recv amount) (label c d'.1).val).val) same).symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
