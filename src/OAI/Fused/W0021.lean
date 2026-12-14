-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0006
import OAI.Computability.BorderVNP.CubeTeamRawStrictReturn
import OAI.Fused.B0381x0
import OAI.Fused.B0368x0
import OAI.Fused.B0392x3
import OAI.Fused.B0336
import OAI.Fused.B0280x3
import OAI.Fused.B0380x0
import OAI.Fused.B0367x2
import OAI.Fused.B0233x2
import OAI.Fused.B0261x0
import OAI.Fused.W0011
import OAI.Fused.B0382x0

-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaInputs
section
/-! # Arena inputs for native row scans before the payload is validated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- A layout-only assignment used to address the native arrays and the single scalar
orientation of a diagonal. No selector or crossing bit is read back from this value. -/
def Layout.addressData (a : Layout) (axis : Fin (a.n+1)) (copies : 1 ≤ a.K) :
    Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
  ⟨axis,a.header.packetBase,a.singleBank,fun _ => (⟨0,copies⟩,fun _ => (0,0)),
    fun _ _ _ => false,fun _ _ _ => false,fun _ _ => false⟩

/-- Operands supplied by the actual header, owner vector and physical address allocation,
before any selector or row declaration has been validated. -/
structure Layout.RawInputs (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase pub m
  allocation : Allocation (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits)
    a.powerBase a.vertexBase a.publicBase w
  fits : (a.scanner frame team decl.1.val a.rowSelectorBits).Fits w
  fields : (a.scanner frame team decl.1.val a.rowSelectorBits).Fields (readings m)
  directory : readings m (frame+78) = a.vertexBase
  owners : ∀ g : Fin a.header.d, readings m (a.ownerBase+g.val) = owner g
  capacity : a.vertexBase+3*vertexPrefix (a.scanner frame team decl.1.val a.rowSelectorBits) (wordOwner owner)
    a.n a.header.blocks (a.header.d*a.header.d) ≤ a.publicBase
  image : CheckImage (LocalRow.rowLayout a.header a.b a.h a.powerBase)
    (source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n) a.n
    (a.header.header+13) (a.header.header+13+a.header.entries) decl.2 m
  checker : LocalRow.Space (LocalRow.rowLayout a.header a.b a.h a.powerBase) w a.n a.b a.h a.K a.s
    (readings pub 0) (a.header.header+13) (a.header.header+13+a.header.entries)
  labelsFit : a.header.d^(a.n+1) ≤ 2^w
  packetFit : packetTrials a.n a.header.d a.header.blocks*(a.h*a.s) < 2^w
  capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w
  afterScratch : LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
  checkSafe : ∀ x ∈ source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n,
    LocalRow.Protected a.n a.h (a.header.header+13)
      (LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s) x

/-- True readbacks of the initial machine image and one ordered arena give all raw scan operands. -/
theorem Layout.rawInputs_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings m) decl.2) :
    a.RawInputs frame team decl copies owner pub m := by
  let A := a.addressData decl.1 copies
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase := rfl
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  refine ⟨seed,a.scanner_allocation frame team decl.1.val a.rowSelectorBits w A rfl rfl primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team decl.1.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team decl.1.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team decl.1.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    ?_,sp.2.1.le,sp.2.2,capFit,?_,?_⟩
  · rw [words.frameBase]; exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
    rw [hdr]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team decl.1.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaSides
section
/-! # Inverting the two raw scatter calls on an actual arena view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter DiagonalResidueRAM OwnedStages OwnedVertex CellDispatch

/-- Physical checker pointers computed from the installed arena. -/
def Layout.checkAddresses (a : Layout) : CheckAddresses :=
  ⟨a.powerBase,a.header.header,a.header.packetBase,a.header.header+13,a.header.header+13+a.header.entries⟩

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mu : Memory w} {r u : Bank w} {es : List (TeamRAM.Event w)}

/-- Read the selector bank of an arbitrary returning strict call in either real directed
orientation. The prefix words and their physical interval are the only routed data required. -/
theorem Layout.RawInputs.strictSide (P : a.RawInputs frame team decl copies owner pub original)
    (p : Symbols a.header.d) (high : Bool) (raw : List Bool) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
    let v := a.checkAddresses
    owner (oriented p high).1 = team →
    (∀ x ∈ src, m x = original x) → readings r 7 = out →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    raw.length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h →
    Resident src m (l.view q) raw →
    Runs pub mac (OwnedStages.strictSide a.n a.b a.h a.K a.s) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s v pub decl p.val.1 p.val.2 u mu ∧
      (∀ x ∈ src, mu x = m x) ∧ (∀ j, Control j → j ≠ 7 → u j = r j) ∧
      u 36 = word w (l.view q+raw.length) ∧ readings u 7 = out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ∧
      ∃ S : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h,
        raw = commonSelectors S decl.1 p ∧ ∀ z : {z : Packet a.n a.header.d a.header.blocks // z.1.1 decl.1 = p},
          SelectorRead.Stored (readings mu) (v.bank+packetIndex z.val*bankWidth a.n a.b a.h a.K a.s) (S z.val) := by
  intro l q src out v owned same cursor prep len bits run
  let A := a.addressData decl.1 copies
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have baseStop : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have singleLow : a.singleBank ≤ a.vertexBase := (Nat.le_add_right ..).trans P.allocation.orderSingles
  have pktLow : a.header.packetBase ≤ a.singleBank := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have curr := P.seed.transfer same
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨en,group⟩ := strict_entry P.seed p high r prep
  have sel : r 36 = word w (l.view q) := by
    apply Fin.ext
    exact prep.selectorCursor.trans (word_val _ _ (prep.selectorCursor ▸ (r 36).isLt)).symm
  have space : RawSideSpace a.header.blocks a.b a.h a.K a.s v a.singleBank out decl.1 p pub src := by
    refine ⟨fr ▸ P.allocation.packets,fr ▸ P.allocation.singles,fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase),
      ⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,?_,fun x y j hj => (P.allocation.singleDest baseStop x y hj).1,
      P.allocation.orderPackets,P.allocation.orderPackets.trans (singleLow.trans before),room.trans_lt P.allocation.endFit,?_,P.checker⟩
    · intro z _ x hx
      by_contra! bad
      have off : x-A.packetAddr z < bankWidth a.n a.b a.h a.K a.s := by
        change x-bankAt v.bank _ z < _; omega
      have outside := (P.allocation.packetDest baseStop z off).1
      have le : A.packetAddr z ≤ x := bad.1
      exact outside ((Nat.add_sub_of_le le).symm ▸ hx)
    · intro x hx
      rcases P.allocation.outside hx with low | hi
      · exact .inl (low.trans_le (pktLow.trans (singleLow.trans before)))
      · exact .inr (room.trans hi)
  exact rawStrict_return v decl p high a.singleBank (l.view q) out src raw en group sel cursor curr.loaded
    (P.image.transfer same) (fr ▸ curr.labels) (fr ▸ curr.singles) space len bits run

/-- The real diagonal singleton scatter supplies the public table and endpoint registers
for its checker. The observed private singleton choices are unrestricted. -/
theorem Layout.RawInputs.diagonalSide (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (OwnedStages.diagonalSide a.n) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s a.checkAddresses pub decl g g u mu := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  let D := A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))
  have room := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r room same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonal_check_words a.checkAddresses decl g D rfl rfl rfl ready.entry ready.selector ready.crossing
    ready.loaded (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) P.checker (P.image.transfer same) ready.prepared
    ready.fields.1 ready.fields.2 ready.labels ready.bank ready.room run

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawArenaRoles
section
/-! # Native returning roles preserve the raw scan's actual source and cursors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter OwnedStages CellDispatch

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Actual received selector-prefix words in every directed view incident with the team. -/
def Layout.RawPrefixes (a : Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (raw : Symbols a.header.d → List Bool) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team →
    (raw p).length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h ∧
      Resident (source l a.powerBase a.n) original (l.view (key (oriented p high))) (raw p)

private theorem strictRoleReturn (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same cursor prep run
  obtain ⟨_,u,mu,_,_,side,checker⟩ := seq_split run
  obtain ⟨len,bits⟩ := views p high owned
  obtain ⟨z,keep,ctrl,_,out,S,_,stored⟩ := P.strictSide p high (raw p) owned same cursor prep len (bits.congr same) side
  let v := a.checkAddresses
  have test := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h) decl.1 p
    a.b a.h a.K a.s v.actual v.claimed S decl.2 z.loaded z.actual z.claimed z.table z.space rfl
    P.labelsFit P.packetFit P.capFit stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checker
  have ret := test.2
  refine ⟨fun x hx => (Fin.ext (ret.outside x (P.checkSafe x hx))).trans (keep x hx),?_,
    ret.cursor.trans ((congrArg Fin.val (ctrl 22 (by decide) (by decide))).trans prep.cursor),
    ret.bound.trans ((congrArg Fin.val (ctrl 23 (by decide) (by decide))).trans prep.bound)⟩
  have restore : readings t 7 = readings u 7 := ret.vertex
  rw [restore,out,cursor]
  simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem diagonalRoleReturn (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (g,g)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same prep run
  let A := a.addressData decl.1 copies
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨_,vert,cur,bound,_,_,safe,_⟩ := diagonal_role_recover (l := l) (A := A) g ready
    (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same) P.checker P.labelsFit P.capFit P.afterScratch
    P.allocation.orderSingles P.checkSafe run
  exact ⟨safe,vert,cur.trans prep.cursor,bound.trans prep.bound⟩

/-- Invert the real branch selected by the quotient and remainder. Both directed
orientations are included, even when a single team owns both symbols. -/
theorem Layout.RawInputs.visit (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have eqn : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ eqn.mp)) ▸ run
    have ret := strictRoleReturn P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ eqn.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · rw [ite_eq_left (eqn.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (eqn.mpr eq)) ▸ run
    have ret := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  · rw [ite_eq_right (hi.ne' ∘ eqn.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawPhysicalScans
section
/-! # Recovering distributed selector scans from the actual returned team programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeArena Physical Physical.Owned Scatter TeamRowSources TeamRowPrepare VPVNP.BurstRAM

variable {a : CubeArena.Layout} {teams w : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → Fin teams} {frame : Fin teams → ℕ}
variable {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
variable {original : Fin teams → Memory w} {raw : Symbols a.header.d → List Bool}

/-- The native group returns, physical frame words and the raw delivered prefixes give
the complete distributed scan. Every preservation assertion in the row induction is
obtained from the genuine scatter and checker of the reached branch. -/
theorem RawScans.of_physical
    (input : ∀ team : Fin teams, a.RawInputs (frame team) team.val decl copies (fun g => (owner g).val) (pub team) (original team))
    (views : ∀ team : Fin teams, a.RawPrefixes (frame team) team.val decl (fun g => (owner g).val) raw (original team))
    (returns : ∀ team, ∃ r es t mt, Runs (pub team) (mac team) (ownedGroups a.n a.b a.h a.K a.s) r (original team) es t mt) :
    Nonempty (RawScans owner pub mac decl raw a.header.blocks a.b a.h a.K a.s) := by
  let l (team : Fin teams) := a.scanner (frame team) team.val decl.1.val a.rowSelectorBits
  let num := fun g : Fin a.header.d => (owner g).val
  let old (team : Fin teams) (m : Memory w) := ∀ x ∈ source (l team) a.powerBase a.n, m x = original team x
  let J (team : Fin teams) (q : ℕ) (v : Word w) (m : Memory w) :=
    old team m ∧ v.val = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q
  have inventory (team : Fin teams) (m : Memory w) (same : old team m) :
      (l team).Fields (readings m) ∧ readings m ((l team).frame+78) = a.vertexBase ∧
        ∀ g < (l team).d, readings m ((l team).ownerBase+g) = wordOwner num g :=
    source_inventory (l := l team) (input team).fields (input team).directory (input team).owners same
  have visit (team : Fin teams) (q : ℕ) (hq : q < (l team).d*(l team).d)
      (owned : wordOwner num (q/(l team).d) = (l team).teamID) (r : Bank w) (m : Memory w) (same : old team m)
      (cursor : readings r 7 = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m)) (es t mt)
      (run : Runs (pub team) (mac team)
        (if q/(l team).d = q%(l team).d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt) :
      old team mt ∧ readings t 7 = readings r 7+(if q/(l team).d = q%(l team).d then 0 else 3*strictVertices a.n (l team).d a.header.blocks) ∧
        readings t 22 = q ∧ readings t 23 = (l team).d*(l team).d := by
    have obs := (input team).visit (views team) ⟨q,hq⟩ owned same cursor prep run
    exact ⟨fun x hx => (obs.1 x hx).trans (same x hx),obs.2⟩
  have advance (team : Fin teams) {q r m es t mt} (hq : q < (l team).d*(l team).d) (start : J team q (r 7) m)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m))
      (run : Visit (pub team) (mac team) (l team) (strictRole a.n a.b a.h a.K a.s)
        (diagonalRole a.n a.b a.h a.K a.s) q r m es t mt) : J team (q+1) (t 7) mt := by
    have bounded : q/(l team).d < (l team).d := (pairAt (l team).d ⟨q,hq⟩).1.isLt
    have word := (inventory team m start.1).2.2 _ bounded
    cases run with
    | skip miss =>
      have foreign : wordOwner num (q/(l team).d) ≠ (l team).teamID := fun h => miss (word.trans h)
      exact ⟨start.1,by simpa only [vertexPrefix,Finset.sum_range_succ,foreign,false_and,ite_false,Nat.add_zero] using start.2⟩
    | offDiagonal mine diff run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_right diff] using run)
      refine ⟨ret.1,?_⟩
      have v := ret.2.1
      change readings _ 7 = _
      rw [v,ite_eq_right diff,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,own,diff,true_and,ne_eq,not_false_eq_true,ite_true,Nat.mul_add,Nat.add_assoc]
    | onDiagonal mine eq run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_left eq] using run)
      refine ⟨ret.1,?_⟩
      change readings _ 7 = _
      rw [ret.2.1,ite_eq_left eq,Nat.add_zero,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,eq,ne_self_iff_false,and_false,ite_false,Nat.add_zero]
  have history (team : Fin teams) : ∃ z m rows gs u mu, J team 0 (z 7) m ∧ ReturnedRows (pub team) (mac team) (l team)
      (strictRole a.n a.b a.h a.K a.s) (diagonalRole a.n a.b a.h a.K a.s) 0 z m rows gs u mu := by
    obtain ⟨r,es,t,mt,run⟩ := returns team
    obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s
      (l team) (wordOwner num) (fun _ => old team) a.vertexBase (input team).fits (input team).seed.frame
      (fun _ _ => rfl) (fun _ => inventory team) (fun _ _ _ _ same => same) (visit team) run
    exact ⟨H.scanStart,original team,H.rows,H.rowEvents,H.afterScan,H.pre,⟨fun _ _ => rfl,by simpa [vertexPrefix,readings] using zero⟩,H.history⟩
  refine ⟨{
    scanLayout := l
    dimension := fun _ => rfl
    resident := J
    history := history
    advance := advance
    owns := ?_
    strict := ?_
    diagonal := ?_ }⟩
  · intro x y v m hs
    simpa only [wordOwner,dite_eq_left x.isLt,num,l,CubeArena.Layout.scanner] using (inventory (owner x) m hs.1).2.2 x.val x.isLt
  · intro p r m gs u mu start prep side
    let team := owner p.val.1
    have owned : num (oriented p false).1 = team.val := rfl
    obtain ⟨len,read⟩ := views team p false owned
    obtain ⟨word,_,_,_,_,S,eqn,stored⟩ := (input team).strictSide p false (raw p) owned start.1 start.2 prep
      len (read.congr start.1) side
    exact ⟨a.checkAddresses,word,S,eqn,stored⟩
  · intro g r m gs u mu start prep side
    exact ⟨a.checkAddresses,(input (owner g)).diagonalSide g start.1 prep side⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
section
/-! # Measuring a returned row from the unvalidated local receive buffer

The native packet stage recovers the selectors of the visited row. Its own
checker forces the received cut length to be the subtotal for these selectors.
This identifies every received cut bit with an actual packet lane or singleton
slot of this row, independently of declarations or guesses on other teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
set_option maxHeartbeats 1600000

variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Each owned endpoint contains a list of bits of its advertised length.
Even the two lists at a co-located pair may be supplied independently. -/
def LocalReceived (a : CubeArena.Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team → ∃ xs : List Bool,
    xs.length = SharedRows.reserved a.header.blocks a.K a.h decl p ∧
      Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view (key (oriented p high))) xs

/-- Measure a genuine strict return from its current raw bits and decoded arena.
Only the returned checker at this endpoint is needed to recover its cut length. -/
theorem rawStrictRole_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 (oriented p high).1 (oriented p high).2 ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  intro l q src same cursor prep run
  obtain ⟨xs,size,read⟩ := views p high owned
  let width := rowSelectorBits a.n a.header.d a.header.blocks a.K a.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have fit : width ≤ xs.length := size ▸ Nat.le_add_right ..
  have plen : (xs.take width).length = width := by simp only [List.length_take,Nat.min_eq_left fit]
  have count : width = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h := by
    rw [show width = _ from strict_rowSelectorBits a.K a.h decl.1 p]
    simp [selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  have prefixRead : Resident src m (l.view q) (xs.take width) := by
    simpa only [rawChunk,List.drop_zero,Nat.add_zero] using
      ((resident_views (power := a.powerBase) (n := a.n) read).congr same).chunk 0 width (Nat.zero_le _)
  obtain ⟨_,u,mu,_,_,stage,checker⟩ := CellDispatch.seq_split run
  obtain ⟨words,sourceKeep,regKeep,_,vertex,S,encoded,stored⟩ :=
    P.strictSide p high (xs.take width) owned same cursor prep (plen.trans count) prefixRead stage
  let v := a.checkAddresses
  have checked := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h)
    decl.1 p a.b a.h a.K a.s v.actual v.claimed S decl.2 words.loaded words.actual words.claimed words.table
    words.space rfl P.labelsFit P.packetFit P.capFit stored words.entry.zero words.entry.one
    words.entry.axis words.entry.left words.entry.right).sound checker
  have slen : (xs.drop width).length = subtotals itemRow (crossCount a.b a.s S) decl.1
      (Sym2.mk p.val.1 p.val.2) decl.1 := by
    apply Eq.trans _ (checked.1 decl.1).symm
    rw [List.length_drop,size]
    exact Nat.add_sub_cancel_left ..
  let suffix := (rowCrossEquiv a.b a.s S decl.1 p).symm ⟨xs.drop width,slen⟩
  let A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
    ⟨decl.1,a.header.packetBase,a.singleBank,S,fun _ _ _ => false,rowSupply suffix,
      SingleRowData.extendSlots (rowSingleton suffix)⟩
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings a.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have co : cut = xs.drop width := by
    have val : (fun z : SingleSlot a.n a.header.d a.header.blocks (a.h*a.b) => A.value z.1.val z.2) = rowSingleton suffix :=
      funext (SingleRowData.extendSlots_apply _)
    dsimp only [cut]
    rw [val]
    exact commonCrossings_decode a.b a.s S decl.1 p ⟨xs.drop width,slen⟩
  have spelling : xs = sel++cut := by rw [co,show sel = xs.take width from encoded.symm,List.take_append_drop]
  have resident : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view q) (sel++cut) :=
    spelling ▸ read
  let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have seed : Seed A l a.powerBase pub original := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,
    P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have z := P.allocation
  have alloc : Allocation A l a.powerBase a.vertexBase a.publicBase w :=
    ⟨z.packets,z.singles,z.orderPackets,z.orderSingles,z.endFit,z.frame,z.header,z.declaration,z.owners,z.powers,z.views⟩
  have ready := strict_ready seed alloc p high r out cursor before room same prep
    (by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa using resident))
    (Resident.slice sel cut [] (by simpa using resident))
  have sep (x : ℕ) (hx : x ∈ src) :
      x < out ∨ out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ≤ x := by
    rcases alloc.outside hx with low | above
    · have first : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans alloc.orderPackets
      have second : A.singleBase ≤ a.vertexBase := (Nat.le_add_right ..).trans alloc.orderSingles
      exact .inl (low.trans_le (first.trans (second.trans before)))
    · exact .inr (room.trans above)
  refine ⟨?_,fun x hx => (Fin.ext (checked.2.outside x (P.checkSafe x hx))).trans (sourceKeep x hx),?_,
    checked.2.cursor.trans ((congrArg Fin.val (regKeep 22 (by decide) (by decide))).trans prep.cursor),
    checked.2.bound.trans ((congrArg Fin.val (regKeep 23 (by decide) (by decide))).trans prep.bound)⟩
  · exact strictRole_return_cost (A.packet p high (l.view q) (l.crossing q)) (A.side a.powerBase l.header out) ready
      v.actual v.claimed decl.2 (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit sep run
  · have restore : readings t 7 = readings u 7 := checked.2.vertex
    change readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks
    rw [restore,vertex,cursor]
    simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- A diagonal visit uses the real layout and private singleton choices. It has
no received selector or crossing input. -/
theorem rawDiagonalRole_cost (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 g g := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  have before : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have ready : DiagonalReady A l a.powerBase g pub r m := diagonal_ready P.seed P.allocation g r before same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonalRole_return_cost (l := l) (pub := pub) (mac := mac) A a.powerBase a.checkAddresses.actual a.checkAddresses.claimed decl.2 g ready
    (by rw [fr]; exact frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same)
    P.checker P.labelsFit P.capFit run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReplaySetup
section
/-! # Instantiating the owned bytecode from its decoded common inputs

The private fiber can vary freely. The scalar layout and every shared word
read by the traversal depend only on the recovered declaration, the true
scheduler, and the two actual directed receiver buffers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows
open TeamRowSources Scatter Assignment Padding.Banks Tally

/-- Literal received lists, before splitting them into selector and crossing parts. -/
def Layout.RawViews (ar : Layout) {w : ℕ} (frame team axis : ℕ) (owner : Fin ar.header.d → ℕ)
    (raw : Symbols ar.header.d → List Bool) (m : Memory w) : Prop :=
  let l := ar.scanner frame team axis ar.rowSelectorBits
  ∀ (p : Symbols ar.header.d) (high : Bool), owner (oriented p high).1 = team →
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (l.view (key (oriented p high))) (raw p)

/-- Numeric resource bounds of the concrete post-geometry arena. -/
structure Layout.ReplayRoom (ar : Layout) (w frame : ℕ) : Prop where
  axes : ar.header.a = ar.n+1
  alphabet : 0 < ar.header.d
  payload : 0 < ar.header.blocks*(ar.h*ar.b)
  positive : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  primary : frame+112 ≤ ar.header.header
  stopFit : ar.stop < 2^w
  fixedFit : LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s < 2^w
  capFit : declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s < 2^w

variable {Team : Type*}
variable (ar : Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)

/-- The actual shared emission of a routed assignment is the selector prefix and
the physical crossing words of its native packet and singleton data. -/
theorem shared_bankData (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) (p : Symbols ar.header.d) :
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) p =
      commonSelectors A.select A.axis p ++ commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2) := by
  intro A
  have singles : (fun z : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value z.1.val z.2) =
      (fun z => lookup q.2 (.inl z)) := by
    funext z
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) z
  rw [singles,commonCrossings_eq_keys]
  rfl

/-- The receiver's original raw buffers, not a presumed private execution, suffice
to initialize the real roles for any assignment with that common emission. -/
theorem Layout.replaySetup {w : ℕ} (code : Team ↪ ℕ) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners)
    (u : Team) (pub : Arg → Word w) (m : Memory w) (decl : LengthDeclaration ar.n ar.header.d)
    (raw : Symbols ar.header.d → List Bool)
    (shape : Routed.trueDeclaration ar.b ar.s q.1 = decl)
    (emits : sharedWords (Routed.trueDeclaration ar.b ar.s q.1) (Routed.physicalShared owners q) = raw)
    (room : ar.ReplayRoom w (readings pub 0))
    (words : ar.ScannerWords (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) (readings pub) (readings m) decl.2)
    (received : ar.RawViews (readings pub 0) (code u) decl.1.val (code ∘ owners q.1) raw m) :
    let l := ar.scanner (readings pub 0) (code u) decl.1.val ar.rowSelectorBits
    let A := bankData q.2 ar.header.packetBase ar.singleBank
    PhysicalSetup (l := l) A (code ∘ owners q.1) ar.powerBase ar.vertexBase ar.publicBase
      (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 pub m := by
  subst decl
  intro l A
  apply ar.physicalSetup_of_words (readings pub 0) (code u) A (code ∘ owners q.1) pub m
    rfl rfl rfl room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words
  intro p high own
  let addr := l.view (key (oriented p high))
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings ar.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have read : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr (sel++cut) := by
    have spell : raw p = sel++cut := (congrFun emits p).symm.trans (shared_bankData ar owners q p)
    exact spell ▸ received p high own
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m addr sel ∧
    Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) m (addr+sel.length) cut
  exact ⟨by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa only [List.nil_append] using read),
    Resident.slice sel cut [] (by simpa only [List.append_nil] using read)⟩

end RoutingISA.CubeArena

namespace Cube.TeamRows

open RoutingISA

/-- Every fetched instruction of a complete owned-group stage is native, including
the positive binary choices. Thus a common extension of two finite tapes forces
identical full runs from the same entry state. -/
theorem ownedGroups_native (n b h K s : ℕ) : ∀ pc, (ownedGroups n b h K s).program.tag pc = .native := by
  apply Code.program_tag_native
  have st := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have dt := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [ownedGroups,scan,body,select,strictRole,diagonalRole,OwnedStages.diagonalSide,Code.block,Code.nativeOnly,
    OwnedStages.strictSide_nativeOnly,OwnedStages.singleStage_nativeOnly,st,dt,Bool.and_self]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedReturnedAssignment
section
/-! # Recovering one routed assignment from all actual team returns

The shared words determine the public selectors and their common cut bits.
Extend each team's actual finite private tape by zeroes, read the expected
number of keys, and replay that assignment from the original machine states.
Native return uniqueness forces each complete actual tape, trace and memory
to equal its replay. In particular, the original tape lengths are recovered
from the runs and the final endpoint banks carry this one assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical Physical.NativeAssignments Scatter Scatter.Assignment Padding.Banks HostAddress
open RoutingISA RoutingISA.Owned DiagonalResidueRAM VPVNP.BurstRAM

/-- Complete native owned-group returns at all teams of a single execution. -/
structure Returns (Team : Type*) (ar : CubeArena.Layout) (w : ℕ) where
  /-- Physical public input registers of each team. -/
  pub : Team → Arg → Word w
  /-- Instruction-table macro environment of each original run. -/
  macros : Team → TeamOpcode.Macros w 8
  /-- Register bank after installation and before ownership scanning. -/
  initialRegs : Team → Bank w
  /-- Physical memory before each ownership traversal. -/
  input : Team → Memory w
  /-- Chronological native events emitted by the original machines. -/
  events : Team → List (TeamRAM.Event w)
  /-- Register banks returned by the original traversals. -/
  finalRegs : Team → Bank w
  /-- Returned physical memories containing vertex and endpoint banks. -/
  output : Team → Memory w
  path : ∀ t, Runs (pub t) (macros t) (ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (initialRegs t) (input t) (events t) (finalRegs t) (output t)

variable {Team : Type*} [DecidableEq Team] {w : ℕ} (ar : CubeArena.Layout)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Team)
variable (code : Team ↪ ℕ) (F : Returns Team ar w)

/-- Chronological private bits of the original returning machine, including every local choice. -/
def Returns.tape (t : Team) : List Bool := (F.events t).flatMap TeamRAM.Event.choices

/-- The actual scanner at one team for the common declared coordinate. -/
def Returns.layout (decl : LengthDeclaration ar.n ar.header.d) (t : Team) : TeamRowPrepare.Layout :=
  ar.scanner (readings (F.pub t) 0) (code t) decl.1.val ar.rowSelectorBits

/-- A complete record of what all returned machines observed. -/
def Returns.observed (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool) :
    Routed.Words ar.n ar.header.d Team := ⟨decl,raw,F.tape ar⟩

/-- Real state and input-bank consequences for the one recovered assignment,
including actual vertex counts, protected inputs, and every owned vertex read. -/
structure Recovered (decl : LengthDeclaration ar.n ar.header.d) (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    Prop where
  traces : ∀ t, TraceOK (F.events t)
    (Routed.dispatchWord owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q t)
    (F.events t).length
  costs : ∀ t, traceCost (F.events t) ≤ 4+(ticks (F.layout ar code decl t) (wordOwner (code ∘ owners q.1))
    (physicalCostAt (F.layout ar code decl t) ar.header.blocks ar.b ar.h ar.K ar.s (chosen ar.b ar.s q.1))+11)
  completion : ∀ t, PhysicalCompletion (l := F.layout ar code decl t)
    (bankData q.2 ar.header.packetBase ar.singleBank) (code ∘ owners q.1) ar.powerBase ar.vertexBase
    (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t)
  endBanks : EndBanks (chosen ar.b ar.s q.1) (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank)
    (fun t => readings (F.output t)) (fun x => lookup q.2 (.inl x)) (demands q.2) ar.K ar.s

/-- From an actual decoded common payload and all returning programs recover
the exact physical private lengths and exactly one routed assignment with the
original machine memories as its endpoint and vertex banks. -/
theorem Returns.recover (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) (emits : sharedWords decl shared = raw)
    (room : ∀ t, ar.ReplayRoom w (readings (F.pub t) 0)) (width : 0 < w)
    (words : ∀ t, ar.ScannerWords (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val)
      (readings (F.pub t)) (readings (F.input t)) decl.2)
    (received : ∀ t, ar.RawViews (readings (F.pub t) 0) (code t) decl.1.val (code ∘ owners shared.1.val) raw (F.input t)) :
    (∀ t, (F.tape ar t).length = (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length) ∧
      ∃! q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners, q.1 = shared.1.val ∧
        Routed.Realizes owners code (F.layout ar code decl) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q
          (F.observed ar decl raw) ∧ Recovered ar owners code F decl q := by
  let l := F.layout ar code decl
  let count t := (teamPrivateKeys ar.b ar.s shared.1.val decl.1 (owners shared.1.val) t).length
  let pad t := ChoiceTape.segment (ChoiceTape.extend (F.tape ar t)) 0 (count t)
  let candidate : Routed.Words ar.n ar.header.d Team := ⟨decl,raw,pad⟩
  have sizes (t : Team) : (pad t).length = count t := by simp [pad,ChoiceTape.segment]
  obtain ⟨q,⟨select,real⟩,unique⟩ := Routed.unique_dispatch_of_decoded owners code l (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) candidate shared emits sizes
  let A := bankData q.2 ar.header.packetBase ar.singleBank
  have prescribed (t : Team) : choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t)) = pad t :=
    congrFun real.2.2 t
  have each (t : Team) :
      TraceOK (F.events t) (choices (l t) (wordOwner (code ∘ owners q.1)) (A.privateTapeAt (l t))) (F.events t).length ∧
      traceCost (F.events t) ≤ 4+(ticks (l t) (wordOwner (code ∘ owners q.1))
        (physicalCostAt (l t) ar.header.blocks ar.b ar.h ar.K ar.s A.axis)+11) ∧
      PhysicalCompletion (l := l t) A (code ∘ owners q.1) ar.powerBase ar.vertexBase
        (F.input t) (fun _ _ => True) (F.finalRegs t) (F.output t) := by
    have installed := ar.replaySetup owners code q t (F.pub t) (F.input t) decl raw real.1 real.2.1
      (room t) (select ▸ words t) (select ▸ received t)
    obtain ⟨fs,r,m,run,trace,budget,done⟩ := ownedGroups_physical_run installed (F.macros t) (F.initialRegs t)
    obtain ⟨suffix,other,compatible⟩ := ChoiceTape.compatible (F.tape ar t) (count t)
    have agreement := (congrArg (· ++ suffix) (trace.2.1.trans (prescribed t))).trans compatible
    obtain ⟨he,hr,hm⟩ := unique_returns (ownedGroups_native ar.n ar.b ar.h ar.K ar.s) run (F.path t) agreement
    rw [he] at trace budget
    rw [hr,hm] at done
    exact ⟨trace,budget,done⟩
  have tapes : pad = F.tape ar := funext fun t => (prescribed t).symm.trans (each t).1.2.1.symm
  have eqn : candidate = F.observed ar decl raw := Routed.Words.ext rfl rfl tapes
  have banks := A.endBanks_of_views width (owners q.1) (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) F.output
    (fun t x own => (each t).2.2.views x (congrArg code own))
  have singles : (fun x : SingleSlot ar.n ar.header.d ar.header.blocks (ar.h*ar.b) => A.value x.1.val x.2) =
      (fun x => lookup q.2 (.inl x)) := by
    funext x
    exact SingleRowData.extendSlots_apply (fun v => lookup q.2 (.inl v)) x
  rw [singles] at banks
  refine ⟨fun t => (congrArg List.length (congrFun tapes t)).symm.trans (sizes t),
    q,⟨select,eqn ▸ real,⟨fun t => (each t).1,fun t => (each t).2.1,fun t => (each t).2.2,banks⟩⟩,?_⟩
  intro q' hq'
  exact unique q' ⟨hq'.1,eqn ▸ hq'.2.1⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
section
/-! # Initializing the raw native traversal from the genuine delivered words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}

/-- The whole delivered row survives the actual constant installation on either owner,
without requiring its prefix or declaration to have passed any check. -/
theorem SharedWriters.raw_arena_views (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (team : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) :
    let hist := H team
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2 es out mem →
        ar.RawViews (readings hist.pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install p high owned
  let l := ar.scanner (readings hist.pub 0) team.val decl.1.val ar.rowSelectorBits
  have destination : (if high then group p.val.2 else group p.val.1) = team := by cases high <;> exact Fin.ext owned
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,_,lower,upper⟩ := writer.declaredRows symbols p
  have read : Resident (pairRegion g) hist.history.val.2.2 base (f.receivedRows g group p) := by
    change Resident _ (H team).history.val.2.2 _ _
    rw [←destination]
    cases high <;> first | exact lower | exact upper
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,symbols.groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  have preserve x (hx : x ∈ pairRegion g) := TeamHistory.install_before hist frame idBase id fit fields install x (hx.2.trans_le arena)
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,CubeArena.Layout.scanner,pairRegion,banks,spacing,symbols.groups,pow_two]
  have pointer : l.view (key (oriented p high)) = base := by
    have shared : l.view (key (oriented p high)) = (TeamRowPrepare.Layout.ofShared g team.val).view (key (oriented p high)) := by
      simp only [l,CubeArena.Layout.scanner,TeamRowPrepare.Layout.view,TeamRowPrepare.Layout.ofShared,banks,spacing]
    rw [shared,TeamRowPrepare.Layout.ofShared_view,symbols.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  change Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) mem (l.view (key (oriented p high))) _
  rw [region,pointer]; exact read.congr preserve

/-- The raw directed rows yield the exact selector slices read by the native candidate loop. -/
theorem SharedWriters.raw_arena_prefixes (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group) (team : Fin (R+1))
    (mem : Memory w)
    (views : ar.RawViews (readings (H team).pub 0) team.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem) :
    ar.RawPrefixes (readings (H team).pub 0) team.val decl (fun x => (group x).val)
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2))) mem := by
  intro p high owned
  let u := if high then group p.val.2 else group p.val.1
  let width := rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have count := (writer.raw_prefix symbols p high ar.powerBase (H u).history.val.2.2 (fun _ _ => rfl)).1
  have read := resident_views (power := ar.powerBase) (n := ar.n) (views p high owned)
  exact ⟨count,by simpa only [rawChunk,List.drop_zero,Nat.add_zero] using read.chunk 0 width (Nat.zero_le _)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedScannerWords
section
/-! # Retaining the actual scanner inputs through shared transmission and lookup installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM CubeHeaderInstall BorderVNP.Cube

/-- All metadata and the immutable declared row array are below the pair
directory. The shared writer may update the physical row count at frame 13. -/
theorem Layout.ScannerWords.transfer {a : Layout} {frame team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {p : Arg → ℕ} {orig out : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (words : a.ScannerWords frame team axis owner p orig rows) (axes : a.header.a = a.n+1)
    (frameLow : frame+112 ≤ a.header.header)
    (same : ∀ x < a.pairDirectory, x ≠ frame+13 → out x = orig x) :
    a.ScannerWords frame team axis owner p out rows := by
  have bank := LocalRow.arenaExtents a
  have powers := a.source_order.2.1
  have dir : a.pairDirectory = a.ownerBase+a.header.d := rfl
  have cap : a.packetEnd+8+a.h ≤ a.powerBase := bank.2.1
  have H : a.header.header+13+2*a.header.entries+a.header.a = a.header.packetBase := rfl
  have primary (j : ℕ) (hj : j < 112) (different : j ≠ 13) : out (frame+j) = orig (frame+j) := by
    exact same _ (by omega) (by omega)
  have primary' (j : ℕ) (hj : j < 112) (different : j ≠ 13) :
      frameField p out j = frameField p orig j := by
    simp only [frameField,words.frameBase]
    exact primary _ hj different
  have hWord (j : ℕ) (hj : j < 13) : out (a.header.header+j) = orig (a.header.header+j) :=
    same _ (by omega) (by omega)
  have entry (s t : Fin a.header.d) (j : Fin (a.n+1)) :
      out (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) =
      orig (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) := by
    have hk := (CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).isLt
    change _ < a.header.d*a.header.d*(a.n+1) at hk
    have shape : a.header.d*a.header.d*(a.n+1) = a.header.entries := by simp [Inputs.entries,axes]
    have hke := hk.trans_le shape.le
    exact same _ (by omega) (by omega)
  have inputs := words.setup
  have loaded : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n p out :=
    ⟨(primary' 59 (by decide) (by decide)).trans inputs.d,(primary' 60 (by decide) (by decide)).trans inputs.axes,
     (primary' 61 (by decide) (by decide)).trans inputs.bc,(primary' 62 (by decide) (by decide)).trans inputs.power,
     (primary' 63 (by decide) (by decide)).trans inputs.header,(hWord 7 (by decide)).trans inputs.blocks,
     (hWord 8 (by decide)).trans inputs.bank,fun j hj =>
       (same (a.powerBase+j) (by omega) (by omega)).trans (inputs.powers j hj)⟩
  exact ⟨words.frameBase,loaded,(hWord 0 (by decide)).trans words.actual,(hWord 1 (by decide)).trans words.claimed,
    fun u v j => (entry u v j).trans (words.table u v j),(primary 0 (by decide) (by decide)).trans words.teamID,
    (primary 56 (by decide) (by decide)).trans words.labelCount,(primary 77 (by decide) (by decide)).trans words.ownersBase,
    (primary 78 (by decide) (by decide)).trans words.triples,(primary 85 (by decide) (by decide)).trans words.views,
    (primary 86 (by decide) (by decide)).trans words.spacing,(primary 88 (by decide) (by decide)).trans words.singleBase,
    (hWord 5 (by decide)).trans words.chosen,(hWord 6 (by decide)).trans words.selectorCount,
    fun g => (same (a.ownerBase+g.val) (by have := g.isLt; omega) (by omega)).trans (words.owners g)⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- A real returning team delivery and the following native lookup installation
preserve all the scanner metadata of the shared writer's physical input. -/
theorem SharedWriters.scannerWords_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (frame count axis : ℕ) (u : Fin (R+1)) (group : Fin ar.header.d → ℕ)
    (rows : Sym2 (Fin ar.header.d) → Fin (ar.n+1) → ℕ) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (table : f.table = ar.table frame count)
    (physicalFrame : g.frame = frame) (frameLow : frame+112 ≤ ar.header.header)
    (axes : ar.header.a = ar.n+1)
    (source : ar.ScannerWords frame u.val axis group (readings (H u).pub) (src u) rows) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits layout w (readings (H u).pub 0) idBase id →
      CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2) →
      ∀ {es out mem}, Runs (H u).pub (H u).macros (CubeConstants.install id)
        (H u).history.val.2.1 (H u).history.val.2.2 es out mem →
        ar.ScannerWords frame u.val axis group (readings (H u).pub) (readings mem) rows := by
  intro layout idBase fit fields es out mem run
  apply source.transfer axes frameLow
  intro x hx different
  have records : ar.pairDirectory ≤ ar.records := by unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory; omega
  have post : ar.pairDirectory ≤ ar.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega
  have kept := TeamHistory.install_before (H u) layout idBase id fit fields run x (hx.trans_le post)
  have prior := writer.returned_static ar frame count table u x (hx.trans_le records) (physicalFrame ▸ different)
  exact (congrArg Fin.val kept).trans prior

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPhysicalDeclaration
section
/-! # Actual native team histories give the distributed declaration checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Raw declaration scans constructed from the successful shared writers, their
real received RAM, and the consecutive installer and owned-group returns on every
team. The only initial table is the decoded *advertised* declaration. -/
theorem SharedWriters.physical_scans (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (copies : 1 ≤ ar.K)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0))
    (table : ∀ u, f.table = ar.table (readings (H u).pub 0) count)
    (atFrame : ∀ u, g.frame = readings (H u).pub 0)
    (words : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val) (readings (H u).pub) (src u) decl.2) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    (∀ u, CubeConstants.Fits layout w (readings (H u).pub 0) idBase id) →
    (∀ u, CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2)) →
    (∀ u, ∃ es out mem fs t mt, Runs (H u).pub (H u).macros (CubeConstants.install id)
      (H u).history.val.2.1 (H u).history.val.2.2 es out mem ∧
      Runs (H u).pub (H u).macros (ownedGroups ar.n ar.b ar.h ar.K ar.s) out mem fs t mt) →
    Nonempty (RawScans group (fun u => (H u).pub) (fun u => (H u).macros) decl
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1
        (Sym2.mk p.val.1 p.val.2))) ar.header.blocks ar.b ar.h ar.K ar.s) := by
  intro layout idBase fits fields stages
  choose es out mem fs t mt install scan using stages
  have initial (u : Fin (R+1)) := writer.scannerWords_after_install ar (readings (H u).pub 0) count decl.1.val u
    (fun x => (group x).val) decl.2 template id (table u) (atFrame u) (room u).primary (room u).axes (words u)
    (fits u) (fields u) (install u)
  have inputs (u : Fin (R+1)) := ar.rawInputs_of_words (readings (H u).pub 0) u.val decl copies
    (fun x => (group x).val) (H u).pub (mem u) (room u).axes (room u).alphabet (room u).payload
    (room u).positive (room u).primary (room u).stopFit (room u).fixedFit (room u).capFit (initial u)
  exact RawScans.of_physical inputs (fun u => writer.raw_arena_prefixes symbols u (mem u)
    (writer.raw_arena_views symbols u template id banks spacing (fits u) (fields u) (install u)))
    (fun u => ⟨out u,fs u,t u,mt u,scan u⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
section
/-! # The full unvalidated shared words at the owned-team replay entry

The returned transmission gives the same raw list in both directed buffers
of a strict symbol row. The table installer writes only after those buffers.
Consequently the input to each team's traversal contains its literal received
word, before any selector check, declaration validation, or private replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- At the actual handoff from installation to the owned-group loop, both the
scalar scanner metadata and all unvalidated row words are resident together.
The single installer trace supplies both conclusions on the same memory. -/
theorem SharedWriters.replayInputs_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (u : Fin (R+1)) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride)
    (room : ar.ReplayRoom w (readings (H u).pub 0)) (table : f.table = ar.table (readings (H u).pub 0) count)
    (pFrame : g.frame = readings (H u).pub 0)
    (source : ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2) :
    let hist := H u
    let frame := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ar.ScannerWords (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val)
        (readings hist.pub) (readings mem) decl.2 ∧
      ar.RawViews (readings hist.pub 0) u.val decl.1.val (fun x => (group x).val) (f.receivedRows g group) mem := by
  intro hist frame idBase fit fields es out mem install
  exact ⟨writer.scannerWords_after_install ar (readings hist.pub 0) count decl.1.val u _ decl.2 template id
      table pFrame room.primary room.axes source fit fields install,
    writer.raw_arena_views symbols u template id banks spacing fit fields install⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
