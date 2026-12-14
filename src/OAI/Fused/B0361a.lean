-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0347
import OAI.Fused.B0225x0
import OAI.Fused.B0284x2
import OAI.Fused.B0350a
import OAI.Fused.B0331
import OAI.Fused.B0349x0

-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteOperands
section
/-! # The profile packet operands at their sewn cable addresses

The physical words in a seed packet are the matched count, histogram, site
staging offset and canonical cable bases in its owning cell. The geometry's
endpoint choices give the source spoke at the origin, and the destination
spoke and source feeder at every terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (a : S)

/-- The fine site of one inserted template node in the sewn layout. -/
def seedSite (v : TemplateSite e) : (G e p bin perm positive first q).Site := .inr ⟨a,v⟩

private noncomputable abbrev J := blocks p.layout bin perm m a
variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
variable (aux : (G e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)

/-- The actual raw operand vector at this seed, using its assigned merged box IDs. -/
noncomputable def physicalRaw : Raw e → ℕ
  | .inl i => i.elim (J p bin perm (m := m) a) (q a).val
  | .inr ⟨v,none⟩ =>
    let G := G e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    CellAddresses.siteBase G cell (cell u) siteID aux ⟨u,rfl⟩
  | .inr ⟨v,some none⟩ => boxID v
  | .inr ⟨v,some (some b)⟩ => (reference e v b).elim 0 fun z =>
    let G := G e p bin perm positive first q
    cableBase G cell aux edgeID portID (.inr (.inr ⟨a,z.1⟩)) z.2

variable (W : CellBanks (G e p bin perm positive first q) cell aux)

private noncomputable abbrev raw := physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID

/-- The address of a strided block lane in a packed cable is its contiguous physical offset. -/
theorem lane_add (base : ℕ) {c w : ℕ} (i : Fin c) (k : Fin w) :
    (⟨base,w,1⟩ : Port).atBit i k = base + (finProdFinEquiv (i,k)).val := by
  simp [Port.atBit,Nat.mul_comm,Nat.add_comm]
  omega

/-- The origin spoke read from the returned raw packet is the true physical selector of its sewn assignment. -/
theorem origin_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inl ())
    let x := originWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID)
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v) (BankPacket.physicalPort m x (.inl t)) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

/-- The selected destination end of a spoke carries the actual terminal's selector blocks. -/
theorem terminal_spoke (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    selector (A := e.count) (j := J p bin perm (m := m) a) (W.read v)
        (BankPacket.physicalPort m x (.inr (.inl ()))) =
      selectors e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext i k
  apply congrArg finTwoEquiv.symm
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inl t⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u false,Nat.clog 2 e.count,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u false (finProdFinEquiv (i,k))

/-- The physical feeder starts at the terminal and has the source template's
copy order even when its count vanishes. -/
theorem terminal_feeders (t : Fin D × Bool) :
    let v := seedSite e p bin perm positive first q a (.inr (.inl t))
    let x := terminalWords e (raw e p bin perm positive first q a cell aux siteID edgeID portID boxID) t
    feeders (b := m) (q a).val (W.read v) (fun u => BankPacket.physicalPort m x (.inr (.inr (.inr u)))) =
      feederBlocks e p bin perm positive first q a (W.wires edgeID portID v) t := by
  intro v x
  funext f i k
  let G := G e p bin perm positive first q
  let u : G.Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change W.read v ((⟨cableBase G cell aux edgeID portID u true,m,1⟩ : Port).atBit i k) = _
  rw [lane_add]
  exact cable_read G cell aux W edgeID portID u true (finProdFinEquiv (i,k))

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankMergeCharges
section
/-! # Static and expanded charges for the merged crossing-bank directory

The new site fragments share the cell's final table order. Their public guard
counts depend only on the fixed profile and gadget shapes. A paid site has
one resolved box block whose factor is visited once for every paid copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical
open private ordered zero ties from OAI.Fused.B0331
open private tie from OAI.Fused.B0331

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Exact static guard charge of a site's frozen record tape. -/
noncomputable def guardNodes (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  Directory.recordNodes ((format e first v).2.map (RecordCode.read (fun _ => 0)))

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,ordered,zero,ties,tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

/-- One-copy factor sweep size at the paid sites; origin and terminal profiles
have no private factor sweeps. -/
noncomputable def sweepNodes : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨i,v⟩) =>
    5 + 10000*((PaidBox.arity e i v+1)*(2^(PaidBox.arity e i v)+1))

private def resolve (boxes : List (List Factor)) : Record → Option BoxBlock
  | .box id base copies stride => some ⟨base,copies,stride,boxes.getD id []⟩
  | _ => none

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

private theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

private theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,ordered,zero,ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- The runtime operands name the site's own one-copy table in the merged list.
At paid sites they also carry the multiplicity of the selected histogram. -/
def ResolvedOperands (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (h : Fin e.count → ℕ) : (v : TemplateSite e) → ((format e first v).1 → ℕ) → Prop
  | .inl _, _ | .inr (.inl _), _ => True
  | .inr (.inr ⟨i,v⟩), x =>
    boxes.getD (x (.inr (.inl ()))) [] = [PaidBox.tableFactor e position i v] ∧
      x (.inr (.inr (.inl none))) = h i

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

/-- The stable public box-number scan establishes the lookup and count conditions
for the installed paid packet in a cell containing both inherited and paid boxes. -/
theorem ordinal_resolvedOperands {Site : Type} {s k w : ℕ}
    (position : e.Entry → ℕ) (first : Fin D × Bool) (h : Fin e.count → ℕ)
    (i : Fin e.count) (v : (e.net i).Site) (r : Fin s)
    (x : BankBoxOrdinal.Input s k w → Bool) (owner : Fin s → ℕ)
    (boxes : Fin s → List (Box Site)) (fs : Site → List Factor)
    (ho : ∀ a, ownerWord x a = owner a) (hc : ∀ a, countWord x a = (boxes a).length)
    (room : ∀ c, (table owner boxes c).length < 2^w)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position i v]]) (off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net i) v)) → ℕ) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    ResolvedOperands e position first merged h (.inr (.inr ⟨i,v⟩))
      (PaidBinding.fields (PaidBox.widths (e.net i) v) (h i) off id physical) := by
  dsimp only [ResolvedOperands]
  refine ⟨?_,rfl⟩
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position i v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have he := resolved_getD x owner boxes ho hc room fs r j
  simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,PaidBinding.fields,
    Sum.elim_inr] using he

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

/-- Static sums of the actual resolved rows and stored tables on a tested set
of physical sites. The constants depend only on the paid identity's template. -/
theorem merged_static_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let rows := fun (z : Σ _ : A, TemplateSite e) =>
      (format e first z.2).2.map (RecordCode.read (x z.1 z.2))
    let mass := localRecords (L e p bin perm positive first q) false prior payload test
    let tested := fun (cost : (Σ _ : A, TemplateSite e) → ℕ) =>
      testedWidth (Sum.elim (fun _ : p.layout.Site => 0) cost) test
    tested (fun z => Directory.recordNodes (rows z)) ≤ (∑ v, guardNodes e first v) * mass ∧
      tested (fun z => Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z))) ≤
        (∑ v, sweepNodes e v) * mass ∧
      tested (fun z => Directory.tableNodes (metadata e position z.2)) ≤ (∑ v, stored e v) * mass := by
  intro rows mass tested
  have hg (z : Σ _ : A, TemplateSite e) : Directory.recordNodes (rows z) = guardNodes e first z.2 :=
    emitted_recordNodes e first _ _
  have hs (z : Σ _ : A, TemplateSite e) :
      Directory.blockNodes (Directory.resolvedRows (tables z.1 z.2) (rows z)) = sweepNodes e z.2 :=
    (emitted_blocks e position first _ 0 (q z.1).val _ _ (hx z.1 z.2)).1
  have ht (z : Σ _ : A, TemplateSite e) : Directory.tableNodes (metadata e position z.2) = stored e z.2 :=
    emitted_tableNodes e position _
  rw [funext hg, funext hs, funext ht]
  exact ⟨static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test,
    static_tile_le e p bin perm positive first q _ false prior payload test⟩

/-- The expanded paid visits are counted once per actual copy at its own
site, and fit directly in the local payload charge of the physical output. -/
theorem merged_visits_tile_le (position : e.Entry → ℕ)
    (x : ∀ (_ : A) (v : TemplateSite e), (format e first v).1 → ℕ)
    (tables : A → TemplateSite e → List (List Factor))
    (hx : ∀ a v, ResolvedOperands e position first (tables a v) (q a).val v (x a v))
    (prior payload : p.layout.Site → ℕ) (test : (L e p bin perm positive first q).Site → Prop) :
    let j := SeedIntervals.blocks p.layout bin perm m
    let visits := fun (z : Σ _ : A, TemplateSite e) =>
      ((Directory.resolvedRows (tables z.1 z.2)
        ((format e first z.2).2.map (RecordCode.read (x z.1 z.2)))).map fun b => b.copies*b.factors.length).sum
    let uses := fun (z : Σ _ : A, TemplateSite e) => bankUses e (j z.1) (q z.1).val z.2
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) visits) test ≤
      localRecords (L e p bin perm positive first q) true (Sum.elim prior (fun _ => 0)) (Sum.elim payload uses) test := by
  intro j visits uses
  have hu : visits = uses := funext fun z => (emitted_blocks e position first _ (j z.1) _ _ _ (hx z.1 z.2)).2
  rw [hu]
  have h : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) uses) test ≤
      testedWidth (fun v => boxCost true (Sum.elim prior (fun _ => 0) v) (Sum.elim payload uses v)) test := by
    apply Finset.sum_le_sum
    intro v _
    by_cases ht : test v
    · simp only [ht,ite_true]
      rcases v with old | seed <;> simp [boxCost,recordCost]
    · simp only [ht,ite_false,le_refl]
  exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEmitBound
section
/-! # Word-width sufficiency for the complete packet emitter

A fixed static coefficient bounds every intermediate address expression, including
relocation of canonical ports. The physical local-record cap controls the count
headers even for a zero-width selector. Together with the actual cell address
bound this removes individual word-fit premises from the packet theorem.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Word Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

private def coefficient {I : Type*} : WidthExpr I → ℕ
  | .const n => n + 1
  | .field _ => 1
  | .binary _ a b => coefficient a + coefficient b

private theorem op_bound (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp [Op.apply]
  omega

private theorem eval_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B : ℕ) (h : ∀ i, x i ≤ B) :
    e.eval x ≤ coefficient e * (B+1) := by
  induction e with
  | field i => simpa only [WidthExpr.eval,coefficient,one_mul] using (h i).trans (Nat.le_succ B)
  | const n =>
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  | binary op a b ia ib =>
    exact (op_bound _ _ _).trans ((Nat.add_le_add ia ib).trans_eq (Nat.add_mul _ _ _).symm)

private theorem fits_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B w : ℕ) (h : ∀ i, x i ≤ B)
    (room : coefficient e * (B+1) < 2^w) : e.Fits w x := by
  induction e with
  | field i => exact (eval_bound (.field i) x B h).trans_lt room
  | const n => exact (eval_bound (.const n) x B h).trans_lt room
  | binary op a b ia ib =>
    change (coefficient a + coefficient b)*(B+1) < 2^w at room
    rw [Nat.add_mul] at room
    exact ⟨ia (by omega),ib (by omega),(eval_bound (.binary op a b) x B h).trans_lt
      (by simpa only [coefficient,Nat.add_mul] using room)⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Static coefficient sufficient for all intermediate addresses of every seed site. -/
noncomputable def addressCoefficient : ℕ := 1 + ∑ z : Output e first, coefficient (expr e first z)

/-- Simultaneous output width sufficiency from one bound on the prepared public values. -/
theorem fits_all {w B : ℕ} (raw : Raw e → ℕ) (h : ∀ r, word e raw r ≤ B)
    (room : addressCoefficient e first * (B+1) < 2^w) (z : Output e first) :
    (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  have hz : coefficient (expr e first z) ≤ addressCoefficient e first :=
    (Finset.single_le_sum (f := fun t => coefficient (expr e first t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)).trans (Nat.le_add_left _ _)
  exact fits_bound _ _ B w (fun _ => h _) ((Nat.mul_le_mul_right _ hz).trans_lt room)

/-- A genuine physical branch supplies all the arithmetic fit obligations, with
location fields bounded by the cell's actual finite bank and directory sizes. -/
theorem fits_physical [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm) {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (s : S) {w addressMax : ℕ} (raw : Raw e → ℕ)
    (counts : ∀ i, raw (.inl i) = i.elim (blocks p.layout bin perm m s) (q s).val)
    (loc : ∀ z, raw (.inr z) ≤ addressMax)
    (room : addressCoefficient e first * (max (BankCharges.bound e * M) addressMax + 1) < 2^w) :
    Fits e w raw ∧ ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  let j := blocks p.layout bin perm m s
  let p' := (q s).val
  let B := max (BankCharges.bound e * M) addressMax
  have hcounts : (fun i => raw (.inl i)) = (fun i => i.elim j p') := funext counts
  obtain ⟨hh,hb⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap s
  have hhead : ∀ r, word e raw r ≤ B := by
    intro r
    rcases r with h | ⟨a,v,h⟩ | z
    · change BankCircuit.headerWord m (fun i => raw (.inl i)) h ≤ B
      rw [hcounts]
      exact (hh h).trans (le_max_left _ _)
    · change PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h ≤ B
      rw [counts]; exact (hb a v h).trans (le_max_left _ _)
    · exact (loc z).trans (le_max_right _ _)
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hsmall : B < 2^w := (Nat.le_succ B).trans_lt ((Nat.le_mul_of_pos_left _ hpos).trans_lt room)
  refine ⟨⟨?_, fun u => (hhead (.inr (.inl u))).trans_lt hsmall⟩,fits_all e first raw hhead room⟩
  rw [hcounts]
  have site (v : TemplateSite e) : BankCharges.volume e j p' v ≤ B :=
    (Nat.le_add_left _ _).trans ((BankCharges.site_le e p bin perm positive first q tile prior payload M cap s v).trans
      (le_max_left _ _))
  exact BankCircuit.headerFits_of_capacity m w j p' (profileCounts_total e _ q s)
    ((site (.inl ())).trans_lt hsmall) ((site (.inr (.inl first))).trans_lt hsmall)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPipeline
section
/-! # End-to-end packet stage on the public geometry directory

The preceding public passes expose the checked count fields and successor
directory. This stage resolves the actual shared/supplied word starts, computes
merged box numbers from the per-site box counts, and emits every tagged sparse
seed-site packet. The earlier gates and the branch-validity wire are shared.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening.StaticRows CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) {S : Type*} [Fintype S]
variable {n u C d k w : ℕ} (seed : S ↪ Fin n) (oldSites oldEdges : ℕ)
variable {τ σ : Type*} [Fintype τ] [Fintype σ]
variable (F : Fields (siteCapacity e oldSites n) (edgeCapacity e oldEdges n) u C d k w τ)
variable (boxCount : Fin (siteCapacity e oldSites n) → Fin w → τ)

private def boxPins (i : BankBoxOrdinal.Input (siteCapacity e oldSites n) k w) : τ :=
  i.2.elim (F.owner i.1) (boxCount i.1)

/-- Exclusive owner-bucket box prefix on the actual successor directory, with the
same site cells as the physical wire/staging address pass. -/
noncomputable def directoryIDs : Frame τ (Fin (siteCapacity e oldSites n) × Fin w) :=
  (BankBoxOrdinal.frame _ _ _).subst (Frame.initial (boxPins e oldSites oldEdges F boxCount))

set_option maxHeartbeats 1000000 in
/-- The first box of a site is exactly the box selected by its merged directory ID.
This also covers inherited sites with several entries and sites contributing an empty list. -/
theorem directory_get {α : Type*} (x : τ → Bool) (boxes : Fin (siteCapacity e oldSites n) → List α)
    (hcount : ∀ v, value (x ∘ boxCount v) = (boxes v).length)
    (room : ∀ c, (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes c).length < 2^w)
    (v : Fin (siteCapacity e oldSites n)) (j : Fin (boxes v).length) (default : α) :
    (BankBoxOrdinal.table (fun v => value (x ∘ F.owner v)) boxes (value (x ∘ F.owner v))).getD
      (value (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b))+j.val) default =
      (boxes v).get j := by
  let z := (Frame.initial (boxPins e oldSites oldEdges F boxCount)).eval x
  have ho (v) : BankBoxOrdinal.ownerWord z v = value (x ∘ F.owner v) := by
    simp [BankBoxOrdinal.ownerWord,z,boxPins,Function.comp_def]
  have hc (v) : BankBoxOrdinal.countWord z v = (boxes v).length := by
    simpa [BankBoxOrdinal.countWord,z,boxPins,Function.comp_def] using hcount v
  have hv : (fun b => (directoryIDs e oldSites oldEdges F boxCount).eval x (v,b)) =
      (fun b => (BankBoxOrdinal.frame (siteCapacity e oldSites n) k w).eval z (v,b)) :=
    funext fun b => Frame.subst_eval _ _ x (v,b)
  rw [hv]
  exact BankBoxOrdinal.frame_getD z _ boxes ho hc room v j default

variable (countPin : S × Option (Fin e.count) × Fin w → τ)

/-- Actual raw word values at all installed locations on the successor's public bits. -/
noncomputable def directoryRaw (x : τ → Bool) (s : S) : Raw e → ℕ :=
  rawWord e seed oldSites oldEdges (Frame.initial countPin) (CellAddressViews.frame F)
    (directoryIDs e oldSites oldEdges F boxCount) x s

/-- Complete fixed seed-site packet stage, including the branch-validity return wire.
The polynomial bounds of the cell address, box scan and packet arithmetic phases are
charged once in addition to the previous public directory frame. -/
theorem pipeline (first : Fin D × Bool) (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e oldSites n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e oldSites n)) k w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ x s, let raw := directoryRaw e seed oldSites oldEdges F boxCount countPin (prior.eval x) s
        Fits e w raw → ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (.inl (s,z,j))) =
          (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  obtain ⟨pack,hsize,hpacket⟩ := installed_packets e seed oldSites oldEdges (Frame.initial countPin)
    (CellAddressViews.frame F) (directoryIDs e oldSites oldEdges F boxCount) first
  let flag : Frame τ Unit := Frame.initial (fun _ => valid)
  let full := (Crossing.parallelFrame pack flag).subst prior
  refine ⟨full,?_,fun x => by simp [full,flag],?_⟩
  · have hs := BankBoxOrdinal.frame_size (siteCapacity e oldSites n) k w
    simp only [Frame.initial_size,zero_add,directoryIDs,Frame.subst_size] at hsize
    simp only [full,flag,Frame.subst_size,Crossing.parallelFrame_size,Frame.initial_size,add_zero]
    omega
  · intro x s raw hfit z hword
    have h := hpacket (prior.eval x) s hfit z hword
    simp only [full,Frame.subst_eval,Crossing.parallelFrame_eval_inl]
    dsimp only [raw,directoryRaw]
    exact h

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankLocationBounds
section
/-! # Bounds on every installed physical address

A local wire start never exceeds the cell's complete canonical, auxiliary
and supplied slab length, including zero-width wires. A merged box prefix
never exceeds the total number of box entries in that cell. These bounds
apply to every location pin consumed by the public packet program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

private theorem start_le {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ) (a : A) :
    CellSlabs.start row width a ≤ ∑ t, width t :=
  (Nat.le_add_right _ _).trans (CellSlabs.end_le_capacity row width a)

/-- Upper bound on a site's local start of a physical cable, even when the cable is empty. -/
theorem wireBase_le {D k p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin k) (portID : P ↪ Fin p)
    (aux : N.Site → ℕ) (v : {v : N.Site // cell v = c})
    (z : {z : N.Edge // N.src z = v.val ∨ N.dst z = v.val}) :
    wireBase N cell c edgeID portID aux v z ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
  unfold wireBase
  split
  · apply (start_le _ _ _).trans
    change guessedSize N cell c ≤ _
    omega
  · exact Nat.add_le_add_left (start_le _ _ _) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

include rep in
set_option maxHeartbeats 600000 in
/-- All non-count packet pins are bounded by the maximum of the actual local bit
capacity and the actual number of merged boxes. No positivity of an individual
site or wire width is needed. -/
theorem raw_location_le (U : ℕ) (hw : U < 2^w)
    (cells : ∀ c, let L := N e p bin perm positive first q
      guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U)
    (boxes : ∀ owner, (∑ i : Fin (siteCapacity e s n),
      if value (x ∘ F.owner i) = owner then value (x ∘ boxCount i) else 0) ≤ U)
    (a : S) (z : Σ v : TemplateSite e, Location e v) :
    directoryRaw e seed s k F boxCount countPin x a (.inr z) ≤ U := by
  let L := N e p bin perm positive first q
  let ids := directoryIDs e s k F boxCount
  let counts := Frame.initial countPin
  have fit c := (cells c).trans_lt hw
  have he (r : Raw e) :
      directoryRaw e seed s k F boxCount countPin x a r =
      value (fun j => (install e seed s k counts (CellAddressViews.frame F) ids).eval x (a,r,j)) :=
    (install_value e seed s k counts _ ids x a r).symm
  rcases z with ⟨v,(_ | _ | r)⟩
  · rw [he,installed_site_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit]
    let t : L.Site := .inr ⟨a,v⟩
    have hs := siteBase_fits L cell (cell t) (siteRows e p oldSite seed) aux ⟨t,rfl⟩
    have hc := cells (cell t)
    dsimp only at hc
    exact ((Nat.le_add_right _ _).trans hs).trans ((Nat.le_add_right _ _).trans hc)
  · let i := siteSlot e s (seed a) v
    let raw (b : BankBoxOrdinal.Input (siteCapacity e s n) h w) : Bool :=
      b.2.elim (x ∘ F.owner b.1) (x ∘ boxCount b.1)
    have ho (j) : BankBoxOrdinal.ownerWord raw j = value (x ∘ F.owner j) := rfl
    have hc (j) : BankBoxOrdinal.countWord raw j = value (x ∘ boxCount j) := rfl
    have hroom c : (∑ j, if BankBoxOrdinal.ownerWord raw j = c then BankBoxOrdinal.countWord raw j else 0) < 2^w := (boxes c).trans_lt hw
    have hi : value (fun b => ids.eval x (i,b)) = value (fun b => (BankBoxOrdinal.frame _ _ _).eval raw (i,b)) := by
      apply congrArg value
      funext b
      rw [show ids.eval x (i,b) = _ from Frame.subst_eval _ _ _ _]
      congr 1
      funext j
      cases j with
      | mk j tag => cases tag <;> simp [raw,Function.comp_def] <;> rfl
    change value (fun b => ids.eval x (i,b)) ≤ U
    rw [hi,BankBoxOrdinal.frame_value raw hroom]
    refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j =>
      if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i ∧ j < i then BankBoxOrdinal.countWord raw j else 0)
      (g := fun j => if BankBoxOrdinal.ownerWord raw j = BankBoxOrdinal.ownerWord raw i then BankBoxOrdinal.countWord raw j else 0)
      (fun j _ => by split_ifs <;> omega)).trans (boxes _)
  · cases hr : reference e v r with
    | none =>
      change rawWord e seed s k counts (CellAddressViews.frame F) ids x a (.inr ⟨v,some (some r)⟩) ≤ U
      simp [rawWord,hr]
    | some z =>
      rcases z with ⟨u,side⟩
      rw [he,installed_endpoint_value e p bin perm positive first q oldSite oldEdge seed portID cell aux F counts ids rep fit a v r u side hr]
      cases side <;> exact (wireBase_le L cell _ _ _ aux _ _).trans (cells _)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankVerified
section
/-! # Verified physical seed-bank packet stage

The Boolean circuit is chosen before the current pack, the input bits, the
histogram branch, or the local table contents. Every represented branch of
the real combining step produces the expected tagged words under a common
tile bound. All address arithmetic is discharged by a single binary-width
inequality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open CellAddressCircuit CellAddressPhysical CellAddresses ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One explicit binary width covering both table-addressing and expression evaluation. -/
noncomputable def packetWidth (M U : ℕ) : ℕ :=
  Nat.clog 2 (addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) + 1)

/-- The chosen width includes the carry bit even at exact powers of two. -/
theorem packetWidth_room (M U : ℕ) :
    addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^(packetWidth e first M U) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The same program verifies all physical inputs, emitting the exact flat records at
every origin, terminal, and repeated paid-table site. A cell layout includes only
the represented internal wires, supplied ports, and actual staged site slots.
The box lists may contain private one-copy tables. Only their counts enter the
public prefix scan. -/
theorem physical_pipeline [NeZero D] (hm : 0 < m) {S : Type} [Fintype S]
    {n s k u C d h w : ℕ} (seed : S ↪ Fin n) {τ σ : Type*} [Fintype τ] [Fintype σ]
    (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
    (boxCount : Fin (siteCapacity e s n) → Fin w → τ) (countPin : S × Option (Fin e.count) × Fin w → τ)
    (prior : Frame σ τ) (valid : τ) :
    ∃ f : Frame σ ((S × Output e first × Fin w) ⊕ Unit),
      f.size ≤ prior.size + (CellAddressViews.frame F).size +
        (2+2*(siteCapacity e s n+1)*BankBoxOrdinal.laneCost (Nat.clog 2 (siteCapacity e s n)) h w) +
        4 + Fintype.card S * ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      (∀ x, f.eval x (.inr ()) = prior.eval x valid) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
        (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
        (portID : P ↪ Fin u) (x : σ → Bool),
        let L := (output e p bin perm positive first q).layout
        let publicBits := prior.eval x
        ∀ (cell : L.Site → Fin C) (aux : L.Site → ℕ) (oldHist oldPayload : p.layout.Site → ℕ)
          (M U : ℕ) {α : Type*} (boxes : Fin (siteCapacity e s n) → List α),
          Represents L cell aux (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed)
            portID F publicBits →
          (∀ a i, value (fun j => publicBits (countPin (a,i,j))) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, value (publicBits ∘ boxCount v) = (boxes v).length) →
          (∀ c, (BankBoxOrdinal.table (fun v => value (publicBits ∘ F.owner v)) boxes c).length ≤ U) →
          (∀ c, guessedSize L cell c + siteSize L cell c aux + suppliedSize L cell c ≤ U) →
          (∀ c, localRecords L true (Sum.elim oldHist (fun _ => 0))
            (Sum.elim oldPayload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (max (BankCharges.bound e * M) U + 1) < 2^w →
          ∀ a (z : Output e first),
            value (fun j => f.eval x (.inl (a,z,j))) =
              (CellSparse.Packet.fieldList CellSparse.Packet.record (emitted e first
                (directoryRaw e seed s k F boxCount countPin publicBits a) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨f,hsize,hvalid,hwords⟩ := pipeline e seed s k F boxCount countPin first prior valid
  refine ⟨f,hsize,hvalid,?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID x L publicBits cell aux oldHist oldPayload
    M U α boxes hrep hcount hbox htotal hcell hcap hroom a z
  let raw := directoryRaw e seed s k F boxCount countPin publicBits a
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hU : U < 2^w := (le_max_right (BankCharges.bound e*M) U).trans_lt
    ((Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans hroom)
  have hboxsum c : (∑ v, if value (publicBits ∘ F.owner v) = c then value (publicBits ∘ boxCount v) else 0) ≤ U := by
    simpa only [hbox,BankBoxOrdinal.table_length] using htotal c
  have hloc := raw_location_le e p bin perm positive first q oldSite oldEdge seed portID cell aux F boxCount countPin
    hrep U hU hcell hboxsum a
  have counts (i : Option (Fin e.count)) : raw (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := by
    simpa [raw,directoryRaw,rawWord] using hcount a i
  obtain ⟨hf,hz⟩ := fits_physical e first p bin perm positive q hm cell oldHist oldPayload M hcap a raw counts hloc hroom
  exact hwords x a hf z (hz z)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankFields
section
/-! # A shared operand type for the sparse records of heterogeneous seed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word.WidthExpr

variable {I J : Type*}

/-- Connect a site's local operand name to the corresponding common field. -/
def rewire (f : I → J) : WidthExpr I → WidthExpr J
  | .const n => .const n
  | .field i => .field (f i)
  | .binary op a b => .binary op (a.rewire f) (b.rewire f)

/-- Rewiring evaluates the very same arithmetic expression on the selected fields. -/
theorem rewire_eval (f : I → J) (x : J → ℕ) (a : WidthExpr I) :
    (a.rewire f).eval x = a.eval (x ∘ f) := by induction a <;> simp [rewire,eval, *]

/-- Rewiring adds zero arithmetic nodes to the expression. -/
theorem rewire_nodes (f : I → J) (a : WidthExpr I) : (a.rewire f).nodes = a.nodes := by
  induction a <;> simp [rewire,nodes, *]

/-- Every intermediate word has the same fit condition after pin selection. -/
theorem rewire_fits (f : I → J) (x : J → ℕ) (w : ℕ) (a : WidthExpr I) :
    (a.rewire f).Fits w x ↔ a.Fits w (x ∘ f) := by induction a <;> simp [rewire,Fits,rewire_eval, *]

end Packing.Word.WidthExpr

namespace Packing.BankPacket

open Word Inherited CellSparse
open private portWords routeWords from OAI.Fused.B0290

variable {I J : Type*}

/-- Select the three common port fields of a local record. -/
def PortCode.rewire (f : I → J) (p : PortCode I) : PortCode J :=
  ⟨p.base.rewire f,p.copyStride.rewire f,p.laneStride.rewire f⟩

/-- Select the common field names of both sides of a compact profile route. -/
def RouteCode.rewire (f : I → J) (r : RouteCode I) : RouteCode J :=
  ⟨r.term.rewire f,r.lanes.rewire f,r.original.rewire f,r.compact.rewire f⟩

/-- All record constructors and packet lengths are preserved by the common wiring. -/
def RecordCode.rewire (f : I → J) : RecordCode I → RecordCode J
  | .zero n w p => .zero (n.rewire f) (w.rewire f) (p.rewire f)
  | .equal n w p q => .equal (n.rewire f) (w.rewire f) (p.rewire f) (q.rewire f)
  | .box i b n d => .box (i.rewire f) (b.rewire f) (n.rewire f) (d.rewire f)
  | .profile n p w h rs => .profile (n.rewire f) (p.rewire f) (w.rewire f)
      (h.map (WidthExpr.rewire f)) (rs.map (RouteCode.rewire f))

private theorem port_read (f : I → J) (x : J → ℕ) (p : PortCode I) :
    (p.rewire f).read x = p.read (x ∘ f) := by simp [PortCode.rewire,PortCode.read,WidthExpr.rewire_eval]

private theorem route_read (f : I → J) (x : J → ℕ) (r : RouteCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by simp [RouteCode.rewire,RouteCode.read,port_read,WidthExpr.rewire_eval]

/-- The site's typed record uses the same real numerical operands on every branch. -/
theorem RecordCode.rewire_read (f : I → J) (x : J → ℕ) (r : RecordCode I) :
    (r.rewire f).read x = r.read (x ∘ f) := by
  cases r <;> simp [RecordCode.rewire,RecordCode.read,WidthExpr.rewire_eval,port_read,route_read,
    List.map_map,Function.comp_def]

private theorem port_words (f : I → J) (p : PortCode I) :
    portWords (p.rewire f) = (portWords p).map (WidthExpr.rewire f) := rfl

private theorem route_words (f : I → J) (r : RouteCode I) :
    routeWords (r.rewire f) = (routeWords r).map (WidthExpr.rewire f) := rfl

/-- The tagged packet expressions use the same word ordinal before and after wiring. -/
theorem RecordCode.rewire_words (f : I → J) (r : RecordCode I) :
    (r.rewire f).words = r.words.map (WidthExpr.rewire f) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    simp [RecordCode.rewire,RecordCode.words,List.flatMap_map,List.map_flatMap,port_words,route_words,WidthExpr.rewire]

/-- Counts and each indexed word of the entire physical record stream survive the wiring. -/
theorem tape_rewire (f : I → J) (rs : List (RecordCode I)) :
    tape (rs.map (RecordCode.rewire f)) = (tape rs).map (WidthExpr.rewire f) := by
  simp only [tape,List.length_map,List.map_cons,WidthExpr.rewire,List.flatMap_map,List.map_flatMap]
  congr 1
  exact List.flatMap_congr fun r _ => r.rewire_words f

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Fixed record formats in a common operand type for all origin, terminal and
paid sites of a seed. The actual input pin map is the physical bank's own map. -/
noncomputable def commonRows (v : TemplateSite e) : List (RecordCode (Prepared e)) :=
  (rows e first v).map (RecordCode.rewire (pin e v))

/-- Reading common fields produces the real bank's origin, terminal, or paid records. -/
theorem commonRows_read (raw : Raw e → ℕ) (v : TemplateSite e) :
    (commonRows e first v).map (RecordCode.read (word e raw)) = emitted e first raw v := by
  simp [commonRows,emitted,List.map_map,Function.comp_def,RecordCode.rewire_read]

/-- The true bank output ordinal is also the ordinal in the common geometry format. -/
theorem commonRows_tape (v : TemplateSite e) :
    tape (commonRows e first v) = (tape (rows e first v)).map (WidthExpr.rewire (pin e v)) :=
  tape_rewire ..

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankPlaced
section
/-! # Compiling the final placement of a frozen heterogeneous bank row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word Inherited CellSparse
open private portWords routeWords from OAI.Fused.B0290
open private rawCode portCode routeCode from OAI.Fused.B0349x0

variable {I : Type*}

/-- The final offsets move the first bit of the port and preserve its internal layout. -/
def PortCode.placed (off : WidthExpr I) (p : PortCode I) : PortCode I :=
  {p with base := .binary .add off p.base}

/-- Both ends of each compact route live in the site's final bit bank. -/
def RouteCode.placed (off : WidthExpr I) (r : RouteCode I) : RouteCode I :=
  {r with original := r.original.placed off,compact := r.compact.placed off}

/-- Shift the cell-local bit addresses and the merged box ID of a frozen record. -/
def RecordCode.placed (off idx : WidthExpr I) : RecordCode I → RecordCode I
  | .zero n w p => .zero n w (p.placed off)
  | .equal n w p q => .equal n w (p.placed off) (q.placed off)
  | .box i b n d => .box (.binary .add idx i) (.binary .add off b) n d
  | .profile n p w h rs => .profile n (p.placed off) w h (rs.map (RouteCode.placed off))

private theorem port_placed (x : I → ℕ) (off : WidthExpr I) (p : PortCode I) :
    (p.placed off).read x = (p.read x).shift (off.eval x) := rfl

private theorem route_placed (x : I → ℕ) (off : WidthExpr I) (r : RouteCode I) :
    (r.placed off).read x = (r.read x).shift (off.eval x) := rfl

/-- Compiling the final placement is exactly the semantic relocation of the frozen row. -/
theorem RecordCode.placed_read (x : I → ℕ) (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).read x = ((r.read x).shift (off.eval x)).rebaseBox (idx.eval x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs => simp [placed,read,Record.shift,Record.rebaseBox,List.map_map,Function.comp_def,port_placed,route_placed]

/-- Each scalar of the marked public history incurs at most one addition at final placement. -/
def moved (off idx : WidthExpr I) : Kind × WidthExpr I → WidthExpr I
  | (.plain,a) => a
  | (.bitAddress,a) => .binary .add off a
  | (.boxID,a) => .binary .add idx a

/-- The scalar address tags are precisely those used by the true physical relocation pass. -/
theorem RecordCode.placed_words (off idx : WidthExpr I) (r : RecordCode I) :
    (r.placed off idx).words = (markedCode r).map (moved off idx) := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have raw (xs : List (WidthExpr I)) : (rawCode xs).map (moved off idx) = xs := by
      simp [rawCode,List.map_map,Function.comp_def,moved]
    have port (z : PortCode I) : (portCode z).map (moved off idx) = portWords (z.placed off) := rfl
    have route (z : RouteCode I) : (routeCode z).map (moved off idx) = routeWords (z.placed off) := rfl
    simp [placed,words,markedCode,List.map_flatMap,List.flatMap_map,raw,port,route,moved]

/-- Only the checked bit and directory prefix words and their resulting sum must fit. -/
theorem moved_fits (x : I → ℕ) (w : ℕ) (off idx : WidthExpr I) (k : Kind) (v : WidthExpr I)
    (a : off.Fits w x) (b : idx.Fits w x) (c : v.Fits w x)
    (total : k.move (off.eval x) (idx.eval x) (v.eval x) < 2^w) :
    (moved off idx (k,v)).Fits w x := by
  cases k with
  | plain => exact c
  | bitAddress => exact ⟨a,c,total⟩
  | boxID => exact ⟨b,c,total⟩

/-- The output gate charge grows by at most two nodes per serialized word
when both final offsets come directly from shared source fields. -/
theorem moved_nodes (off idx : I) (k : Kind) (v : WidthExpr I) :
    (moved (.field off) (.field idx) (k,v)).nodes ≤ v.nodes+2 := by
  cases k <;> simp [moved,WidthExpr.nodes] <;> omega

end Packing.BankPacket

namespace Packing.BankJoint

open BankPacket Crossing Shortening.StaticRows CellSparse Word

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Operand names for frozen paid sites, together with their two final offsets. -/
abbrev PlacedFields := Bool ⊕ Prepared e

/-- Final sparse record template for a newly born or later retained seed site. -/
noncomputable def placedRowsCode (v : TemplateSite e) : List (RecordCode (PlacedFields e)) :=
  (commonRows e first v).map fun r => (r.rewire Sum.inr).placed (.field (.inl false)) (.field (.inl true))

/-- The only extra operands at final placement are the site's bit and box prefix.
Every origin, terminal and paid record uses its stored one-copy birth fields. -/
theorem placedRowsCode_read (birth : Raw e → ℕ) (off idx : ℕ) (v : TemplateSite e) :
    let x := Sum.elim (fun b => if b then idx else off) (word e birth)
    (placedRowsCode e first v).map (RecordCode.read x) =
      (emitted e first birth v).map fun r => (r.shift off).rebaseBox idx := by
  intro x
  rw [← commonRows_read e first birth v]
  simp [placedRowsCode,List.map_map,Function.comp_def,RecordCode.placed_read,RecordCode.rewire_read,
    WidthExpr.eval,x]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end
