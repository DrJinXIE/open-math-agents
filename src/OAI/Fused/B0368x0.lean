-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0353x2
import OAI.Fused.B0253x1
import OAI.Fused.B0354
import OAI.Fused.B0296
import OAI.Fused.B0337
import OAI.Fused.B0322x2
import OAI.Fused.B0298x0
import OAI.Fused.B0221

-- SOURCE OAI.Computability.BorderVNP.CubeTeamDeclarationReturn
section
/-! # Recovering the unique declaration from the distributed native verifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM TeamRowPrepare

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- Actual ordered-visit histories, their propagated memory state, and the owner cell read
by the dispatch instruction. These data are independent of the selector tuple. -/
structure DispatchScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (n b h K s : ℕ) where
  /-- The actual row dispatcher layout on each team. -/
  scanLayout : Team → Layout
  /-- All teams scan the same alphabet. -/
  dimension : ∀ team, (scanLayout team).d = d
  /-- Memory invariant at a real ordered-pair cursor. -/
  resident : Team → ℕ → Word w → Memory w → Prop
  /-- Native row-by-row history obtained from each team return. -/
  history : ∀ team, ∃ r m rows es t mt, resident team 0 (r 7) m ∧
    ReturnedRows (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s)
      0 r m rows es t mt
  /-- The memory invariant survives every reached native visit, including skipped rows. -/
  advance : ∀ team {q r m es t mt}, q < (scanLayout team).d*(scanLayout team).d → resident team q (r 7) m →
    ReadyRow (scanLayout team) (readings m) q (.ofWords r m) →
    Visit (pub team) (mac team) (scanLayout team) (strictRole n b h K s) (diagonalRole n b h K s) q r m es t mt →
    resident team (q+1) (t 7) mt
  /-- On the team assigned the first symbol, the actual owner probe identifies that team. -/
  owns : ∀ (x y : Fin d) {v : Word w} (m : Memory w), resident (owner x) (finProdFinEquiv (x,y)).val v m →
    readings m ((scanLayout (owner x)).ownerBase+x.val) = (scanLayout (owner x)).teamID

/-- The reached check states for a shared selector tuple in real team traversals. The
supplied facts concern only the addressed frame, table and selector words. -/
structure CheckedScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d)
    (select : Packet n d blocks → Selector n K h) (b s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- Addressed checker entry and stored selector words produced by an actual strict scatter.
  Only the lower owner's canonical orientation is used to recover a strict row. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
        (v.bank+packetIndex z.val*bankWidth n b h K s) (select z.val)
  /-- Addressed checker entry produced by an actual repeated-symbol scatter. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {select : Packet n d blocks → Selector n K h}

/-- At the row's canonical owner, the diagonal and strict return paths both force the
advertised vector. This holds even when the strict pair has the same owner at both ends. -/
theorem CheckedScans.row_counts (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w) :
    ∀ row j, decl.2 row j = subtotals itemRow (crossCount b s select) decl.1 row j := by
  have canonical (x y : Fin d) (order : x ≤ y) : ∀ j, decl.2 (Sym2.mk x y) j =
      subtotals itemRow (crossCount b s select) decl.1 (Sym2.mk x y) j := by
    let q := finProdFinEquiv (x,y)
    let team := owner x
    have shape := runs.dimension team
    obtain ⟨r,m,_,_,_,_,init,path⟩ := runs.history team
    obtain ⟨a,ma,ys,u,mu,resident,ready,visit⟩ := path.visit_at (runs.resident team) init
      (fun range hm ready visit => runs.advance team range hm ready visit) q.val (Nat.zero_le _) (by rw [shape]; exact q.isLt)
    have de : q.val / (runs.scanLayout team).d = x.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.1.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have re : q.val % (runs.scanLayout team).d = y.val := by
      rw [shape]; exact congrArg (fun z : Fin d × Fin d => z.2.val) (finProdFinEquiv.symm_apply_apply (x,y))
    have owns : readings ma ((runs.scanLayout team).ownerBase+q.val/(runs.scanLayout team).d) = (runs.scanLayout team).teamID :=
      de ▸ runs.owns x y ma resident
    cases visit with
    | skip miss => exact (miss owns).elim
    | offDiagonal _ different run =>
      have hxy : x < y := lt_of_le_of_ne order (fun eqn => different (de.trans ((congrArg Fin.val eqn).trans re.symm)))
      let pair : Symbols d := ⟨(x,y),hxy⟩
      exact strictRole_counts decl select pair run (fun scatter => runs.strict pair resident ready scatter) labels packets cap
    | onDiagonal _ same run =>
      have eqn : x = y := Fin.ext (de.symm.trans (same.trans re))
      subst y
      exact diagonalRole_counts decl select x run (fun scatter => runs.diagonal x resident ready scatter) labels cap
  intro row
  induction row using Sym2.inductionOn with
  | _ x y =>
    rcases le_total x y with hxy | hyx
    · exact canonical x y hxy
    · rw [Sym2.eq_swap (a := x) (b := y)]; exact canonical y x hyx

/-- All team checks and an actual public-minimum return force both the physical declaration
and every supplied total cell. The public scanner may be any team with the parsed table. -/
theorem CheckedScans.passes (runs : CheckedScans owner pub mac decl select b s)
    (labels : d^(n+1) ≤ 2^w) (packets : packetTrials n d blocks*(h*s) < 2^w)
    (cap : declarationCap n d blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w} {es t mt}
    (minRun : Runs p mc CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = d*d*(n+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = n+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    passesLengths b s select decl ∧ ∀ j : Fin (n+1),
      readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨least,totals⟩ := publicMinimum_return decl minRun fit shape dim index table
  exact ⟨(rows_and_minimum_iff owner b s select decl).mp ⟨fun _ _ _ => runs.row_counts labels packets cap _,least⟩,totals⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRawDeclaration
section
/-! # Recovering one global selector tuple from real canonical-owner returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch Physical Physical.Owned Tally Scatter TeamRowPrepare VPVNP.BurstRAM

variable {Team : Type*} {w n d blocks b h K s : ℕ}

/-- On a strict row its public selector word identifies every physical selector at that row.
Assignments on other rows do not enter this equality. -/
theorem equal_selectors_at {i : Fin (n+1)} {sym : Symbols d} {u v : Packet n d blocks → Selector n K h}
    (eqn : commonSelectors u i sym = commonSelectors v i sym) (p : Packet n d blocks) (row : p.1.1 i = sym) :
    u p = v p := by
  have decoded := (commonSelectors_decode u i sym).symm.trans ((congrArg
    (decodeSelectors n K h (packetVisits blocks i sym).length) eqn).trans (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr row)

/-- Raw-prefix evidence on actual scatter returns. Each canonical owner supplies its own
selector witnesses and the corresponding physically stored words; no global tuple is given. -/
structure RawScans (owner : Fin d → Team) (pub : Team → Arg → Word w)
    (mac : Team → TeamOpcode.Macros w 8) (decl : LengthDeclaration n d) (raw : Symbols d → List Bool)
    (blocks b h K s : ℕ) extends DispatchScans owner pub mac n b h K s where
  /-- The actual lower-owner strict scatter observed the received selector prefix and left
  its decoded fields in the final packet bank. -/
  strict : ∀ (p : Symbols d) {r m gs u mu},
    resident (owner p.val.1) (finProdFinEquiv p.val).val (r 7) m →
    ReadyRow (scanLayout (owner p.val.1)) (readings m) (finProdFinEquiv p.val).val (.ofWords r m) →
    Runs (pub (owner p.val.1)) (mac (owner p.val.1)) (OwnedStages.strictSide n b h K s) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner p.val.1)) decl p.val.1 p.val.2 u mu ∧
      ∃ localSelect : Packet n d blocks → Selector n K h, raw p = commonSelectors localSelect decl.1 p ∧
        ∀ z : {z : Packet n d blocks // z.1.1 decl.1 = p}, SelectorRead.Stored (readings mu)
          (v.bank+packetIndex z.val*bankWidth n b h K s) (localSelect z.val)
  /-- Repeated-symbol scatters restore the corresponding native checker inputs. -/
  diagonal : ∀ (x : Fin d) {r m gs u mu}, resident (owner x) (finProdFinEquiv (x,x)).val (r 7) m →
    ReadyRow (scanLayout (owner x)) (readings m) (finProdFinEquiv (x,x)).val (.ofWords r m) →
    Runs (pub (owner x)) (mac (owner x)) (OwnedStages.diagonalSide n) r m gs u mu →
    ∃ v : CheckAddresses, CheckWords blocks b h K s v (pub (owner x)) decl x x u mu

variable {owner : Fin d → Team} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
    {decl : LengthDeclaration n d} {raw : Symbols d → List Bool}

/-- The square scan actually entered the lower owner's strict role for every increasing
symbol pair. Inverting the role sequence extracts the scatter's real chronological prefix. -/
theorem DispatchScans.strict_visit (scans : DispatchScans owner pub mac n b h K s) (p : Symbols d) :
    let team := owner p.val.1
    let q := (finProdFinEquiv p.val).val
    ∃ r m es u mu, scans.resident team q (r 7) m ∧ ReadyRow (scans.scanLayout team) (readings m) q (.ofWords r m) ∧
      Runs (pub team) (mac team) (OwnedStages.strictSide n b h K s) r m es u mu := by
  intro team q
  obtain ⟨r,m,_,_,_,_,start,returned⟩ := scans.history team
  have inRange : q < (scans.scanLayout team).d*(scans.scanLayout team).d := by
    rw [scans.dimension]; exact (finProdFinEquiv p.val).isLt
  obtain ⟨v,mv,_,y,my,reachable,ready,visit⟩ := returned.visit_at (scans.resident team) start
    (fun range hm h v => scans.advance team range hm h v) q (Nat.zero_le _) inRange
  have left : q/(scans.scanLayout team).d = p.val.1.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.1.val) (finProdFinEquiv.symm_apply_apply p.val)
  have right : q%(scans.scanLayout team).d = p.val.2.val := by
    rw [scans.dimension]; exact congrArg (fun a : Fin d × Fin d => a.2.val) (finProdFinEquiv.symm_apply_apply p.val)
  have owns := scans.owns p.val.1 p.val.2 mv reachable
  cases visit with
  | skip miss => exact (miss (left ▸ owns)).elim
  | onDiagonal _ same => exact ((ne_of_lt p.property) (Fin.ext (left.symm.trans (same.trans right)))).elim
  | offDiagonal _ _ run =>
    obtain ⟨es,u,mu,_,_,scatter,_⟩ := seq_split run
    exact ⟨v,mv,es,u,mu,reachable,ready,scatter⟩

/-- Native lower-owner returns give one unique global selector function. Its row prefixes
agree with the delivered words, and its values inhabit all the reached physical checker
banks, including after both singleton orientations and the vertex-directory stage. -/
theorem RawScans.recover (scans : RawScans owner pub mac decl raw blocks b h K s) :
    ∃! u : Packet n d blocks → Selector n K h,
      (∀ p : Symbols d, raw p = commonSelectors u decl.1 p) ∧ Nonempty (CheckedScans owner pub mac decl u b s) := by
  have valid (p : Symbols d) : (decodeSelectors n K h (packetVisits blocks decl.1 p).length (raw p)).isSome := by
    obtain ⟨_,_,_,_,_,resident,ready,run⟩ := scans.toDispatchScans.strict_visit p
    obtain ⟨_,_,localSelect,he,_⟩ := scans.strict p resident ready run
    rw [he,commonSelectors_decode]
    rfl
  obtain ⟨u,words,unique⟩ := (validPrefixes_iff_existsUnique decl.1 raw).mp valid
  refine ⟨u,⟨words,⟨{ toDispatchScans := scans.toDispatchScans, strict := ?_, diagonal := scans.diagonal }⟩⟩,
    fun v hv => unique v hv.1⟩
  intro p r m gs y my resident ready run
  obtain ⟨v,data,localSelect,he,stored⟩ := scans.strict p resident ready run
  exact ⟨v,data,fun z => equal_selectors_at (he.symm.trans (words p)) z.val z.property ▸ stored z⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamScheduledMinimum
section
/-! # The minimum check on columns materialized by the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA Cube.Physical VPVNP.BurstRAM

/-- Exact columns in the actual output of the declaration parser. Every summand is the
word at the matching dense-array offset, including padding zeros. -/
theorem columns_of_decoded (dyn : HeaderDecode.Layout) (l : CubeLengths.Layout) (initial : ℕ → ℕ)
    (dense : l.claimed = dyn.dense) (target : l.totals = dyn.totals) (dim : l.coordinates = dyn.a)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense) :
    CubeLengths.ColumnsAgree l (dyn.finalImage initial) (dyn.d*dyn.d) := by
  intro j hj
  have hj' : j < dyn.a := dim ▸ hj
  rw [target,dyn.finalTotal initial hj']
  unfold CubeLengths.columnPrefix
  rw [dim,dense]
  apply Finset.sum_congr rfl
  intro k hk
  apply (dyn.finalEntry initial ?_ separate).symm
  calc k*dyn.a+j < (k+1)*dyn.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)

/-- Every schedule return of the header decoder and the following minimum check forces
all total words and the first minimum. The native decoder writes these sums itself. -/
theorem scheduledMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (decl : LengthDeclaration n d) (dyn : HeaderDecode.Layout) {r : Bank w} {m : Memory w}
    {es u mu fs t mt} (decode : Runs pub mac HeaderDecode.program r m es u mu)
    (minimum : Runs pub mac CubeLengths.minimum u mu fs t mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings m))
    (primary : readings pub 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = d) (axes : dyn.a = n+1) :
    let l := CubeLengths.layout (readings pub) (readings mu)
    CubeLengths.Fits w (readings pub) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
        ∀ j : Fin (n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  have img : readings mu = dyn.finalImage (readings m) := ((HeaderDecode.program_run dyn r m fits atFrame
    primary header totalsRoom separate sumRoom).sound decode).2
  have columns : CubeLengths.ColumnsAgree l (readings mu) (d*d) := by
    rw [img,← radix]
    exact columns_of_decoded dyn l (readings m) dense target dim separate
  have least := ((CubeLengths.minimum_run (mac := mac) u mu fit).sound minimum).1
  exact ((CubeLengths.public_iff table (dim.trans axes) index).mp ⟨columns,least⟩).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedRole
section
/-! # Executing and verifying one actual strict endpoint role -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned RoutingISA.OwnedStages Physical Physical.Owned Tally Scatter VPVNP.BurstRAM

variable {w n d blocks b h K s : ℕ}

/-- Data recovered after the real scatter, vertex directory append and coordinate checks.
The intermediate memory witnesses the packet-bank writes used by the verifier. -/
structure StrictReturn (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
    (src : Set ℕ) (actual : ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  /-- Both reserved ordinal registers retain their incoming values. -/
  cursors : readings t 22 = readings r 22 ∧ readings t 23 = readings r 23
  /-- The physical append cursor records the complete half-cube directory. -/
  vertex : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  /-- Every read-only source for this or a later endpoint retains its actual word. -/
  source : ∀ a ∈ src, mt a = m a
  /-- Intermediate bank, terminal checker state and all protected memory words. -/
  stages : ∃ u mu, SideResult D A src r m u mu ∧
    LocalRow.Return h actual (LocalRow.head (layout D A.power A.header) n b h K s)
      (readings u) (readings mu)
      (subtotals itemRow (crossCount b s D.select) D.axis (Sym2.mk D.pair.val.1 D.pair.val.2))
      (.ofWords t mt)

/-- The actual strict endpoint stage consumes its genuine local choice stream and
passes the real row test for an authentic declaration. The selectors used in the
test come from the packet bank written by this very execution. -/
theorem strictRole_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {src : Set ℕ}
    (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h) (r : Bank w) (m : Memory w)
    (ready : SideReady D A pub src r m) (actual claimed : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ)
    (input : CheckImage (layout D A.power A.header) src n actual claimed rows m)
    (space : LocalRow.Space (layout D A.power A.header) w n b h K s (readings pub 0) actual claimed)
    (labelsFit : d^(n+1) ≤ 2^w) (packetFit : packetTrials n d blocks*(h*s) < 2^w)
    (capFit : declarationCap n d blocks b h s < 2^w)
    (auth : passesLengths b s D.select (D.axis,rows))
    (directorySep : ∀ a ∈ src, a < A.out ∨ A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ a)
    (checkSep : ∀ a ∈ src, LocalRow.Protected n h actual
      (LocalRow.head (layout D A.power A.header) n b h K s) a) :
    TraceRun pub mac (strictRole n b h K s) r m (rowChoices packetTrialValid D.choices)
      (sideCost D A + LocalRow.strictTicks n b h K s blocks D.axis D.pair)
      (StrictReturn D A src actual r m) := by
  let L := layout D A.power A.header
  have tail (u : Bank w) (mu : Memory w) (side : SideResult D A src r m u mu) :
      TraceRun pub mac (LocalRow.strictChecked n b h K s) u mu [] (LocalRow.strictTicks n b h K s blocks D.axis D.pair)
        (StrictReturn D A src actual r m) := by
    have keep (a : ℕ) (ha : a ∈ src) : mu a = m a := by
      rcases directorySep a ha with below | above
      · exact side.source a ha below
      · exact side.above a ha above
    have im := input.transfer keep
    have loaded := ready.protect.loaded ready.loaded keep
    have old (j : Reg) (hj : Control j) (hne : j ≠ 7) : readings u j = readings r j :=
      congrArg Fin.val (side.keep j hj hne)
    have stored (p : {p : Packet n d blocks // p.1.1 D.axis = D.pair}) :
        SelectorRead.Stored (readings mu) (L.bank + packetIndex p.val*bankWidth n b h K s) (D.select p.val) := by
      simpa only [L,layout,OwnedVertex.bankAt,ready.stride] using
        stored_after_strictSide ready side p.val p.property
    have checked := LocalRow.strictChecked_run pub mac u mu L D.axis D.pair b h K s actual claimed
      D.select rows loaded im.actualAt im.claimedAt im.table space rfl labelsFit packetFit capFit stored
      ((old 0 (by decide) (by decide)).trans ready.entry.zero)
      ((old 1 (by decide) (by decide)).trans ready.entry.one)
      ((old 4 (by decide) (by decide)).trans ready.entry.axis)
      ((old 14 (by decide) (by decide)).trans ready.entry.left)
      ((old 15 (by decide) (by decide)).trans ready.entry.right)
    have valid := checked.complete (fun j => (auth.1 (Sym2.mk D.pair.val.1 D.pair.val.2) j).symm)
    apply (traceRun_unsigned valid (LocalRow.strictChecked_unsigned n b h K s)).mono le_rfl
    intro t mt verified
    refine ⟨⟨verified.cursor.trans (old 22 (by decide) (by decide)),
      verified.bound.trans (old 23 (by decide) (by decide))⟩,verified.vertex.trans side.output,?_,u,mu,side,verified⟩
    intro a ha
    exact (Fin.ext (verified.outside a (checkSep a ha))).trans (keep a ha)
  simpa only [strictRole,List.append_nil] using (strictSide_run D A pub mac src r m ready).seq tail

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTriple
section
/-! # The selected cube lookup triple produced by the actual strict-side emitter

Dense packet-trial rank and local half-cube rank are the two physical loop
indices. The selector ordinal comes from the packet's freshly scattered bits.
The vertex ordinal includes the orientation bit of the grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Physical.VertexIndex
open BorderVNP.Cube.Tally BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open VPVNP.BurstRAM VPVNP.MotifBase RoutingISA RoutingISA.OwnedStages RoutingISA.OwnedVertex
open DiagonalTallyPacketEmit (Visit)
open scoped Classical

variable {n d blocks b h K s w : ℕ}

/-- A lookup visit with the packet's absolute bank address, genuine selected
term, vertex, attached demand words and incident supply words. -/
def visit (base stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (demand : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (supply : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (pv : Packet n d blocks × Vertex (n+1)) : Visit n b h K s :=
  ⟨bankAt base stride pv.1,select pv.1,pv.2,demand pv.1,supply pv.1⟩

/-- Every three-word record in a chronological list of concrete visits. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (xs : List (Visit n b h K s)) : Prop :=
  ∀ i : Fin xs.length, (xs[i.val]).tripleAt mem (base+3*i.val)

/-- Protecting the addressed triple interval suffices for preserving every visit. -/
theorem Stored.preserve {x y : ℕ → ℕ} {base : ℕ} {xs : List (Visit n b h K s)} (records : Stored x base xs)
    (keep : ∀ a, base ≤ a → a < base+3*xs.length → y a=x a) : Stored y base xs := by
  intro i
  have idx := i.isLt
  obtain ⟨bank,sel,ver⟩ := records i
  exact ⟨(keep _ (by omega) (by omega)).trans bank,(keep _ (by omega) (by omega)).trans sel,
    (keep _ (by omega) (by omega)).trans ver⟩

/-- Adjacent directories concatenate in their native order. -/
theorem Stored.append {mem : ℕ → ℕ} {base : ℕ} {xs ys : List (Visit n b h K s)}
    (first : Stored mem base xs) (second : Stored mem (base+3*xs.length) ys) : Stored mem base (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · rw [List.getElem_append_left left]
    exact first ⟨_,left⟩
  · have bound : i.val < xs.length+ys.length := by simpa only [List.length_append] using i.isLt
    let j : Fin ys.length := ⟨i.val-xs.length,by omega⟩
    rw [List.getElem_append_right (by omega)]
    have addr : base+3*i.val=base+3*xs.length+3*j.val := by dsimp [j]; omega
    rw [addr]
    exact second j

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)
variable {pub : Arg → Word w} {src : Set ℕ} {r t : Bank w} {m mt : Memory w}

local notation "reading" => visit D.base D.stride D.select D.demand D.supply

/-- The three words of the actual emitted record at a given dense rank match
all three fields requested by the vertex-table lookup. -/
theorem side_rank (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt)
    (i : Fin (CubeVisits.packets n d blocks*2^n)) :
    (reading (CubeVisits.atRank D.axis D.pair D.high blocks i)).tripleAt (readings mt) (A.out+3*i.val) := by
  obtain ⟨⟨pidx,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  let trial := (densePacketEquiv D.axis D.pair).symm pidx
  let p := (packetRowEquiv D.axis D.pair trial).val
  let bank := bankAt D.base D.stride p
  let v := (owned p D.axis D.high j).val
  have positive : 1 < 2^w := by have := ready.singleFit.frameFit; omega
  have sel := (scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons p
    (packetRowEquiv D.axis D.pair trial).property).rank
  have index : selectedPrefix (blocks := blocks) D.axis D.pair trial.val.val = pidx.val :=
    (densePacketEquiv_val D.axis D.pair trial).symm.trans (congrArg Fin.val ((densePacketEquiv D.axis D.pair).apply_symm_apply pidx))
  have rank : (finProdFinEquiv (pidx,j)).val = pidx.val*2^n+j.val := by
    change j.val+2^n*pidx.val = _; ring
  have actual := rowImage_at D.axis D.pair D.high D.base D.stride (selectorWidth n K h) A.out
    (readings (scattered D A m)) trial.val trial.property j
  dsimp only at actual
  simp only [CubeVisits.atRank,Equiv.symm_apply_apply]
  change (reading (p,v)).tripleAt (readings mt) (A.out+3*(finProdFinEquiv (pidx,j)).val)
  rw [rank,result.image]
  rw [index] at actual
  exact ⟨actual.1,actual.2.1.trans sel,actual.2.2⟩

/-- The full half-cube directory written by one genuine strict-side native
return, including all real selectors, and including a possible empty packet row. -/
theorem side_stored (ready : SideReady D A pub src r m) (result : SideResult D A src r m t mt) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  intro i
  have hi : i.val < CubeVisits.packets n d blocks*2^n := by
    simpa only [List.length_map,CubeVisits.row,List.length_ofFn] using i.isLt
  simpa only [List.getElem_map,CubeVisits.row,List.getElem_ofFn] using side_rank D A ready result ⟨i.val,hi⟩

/-- The subsequent authentic declaration check preserves the directory. It
touches only its subtotal and temporary descriptor before the emitted records. -/
theorem strict_stored {actual : ℕ} (ready : SideReady D A pub src r m)
    (ret : StrictReturn D A src actual r m t mt)
    (subtotal : actual+(n+1) ≤ A.out) (scratch : LocalRow.head (layout D A.power A.header) n b h K s+8+h ≤ A.out) :
    Stored (readings mt) A.out ((CubeVisits.row D.axis D.pair D.high blocks).map reading) := by
  obtain ⟨u,mu,side,verified⟩ := ret.stages
  exact (side_stored D A ready side).preserve fun a lo _ =>
    verified.outside a ⟨.inr (subtotal.trans lo),.inr (scratch.trans lo)⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPositive
section
/-! # Event signs of the native owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
open private scan Indexing Indexing.lookup Indexing.advance ownerCode from OAI.Fused.B0254

private theorem mode_program_positive (xs : List Mode) : (program xs).positive = true := by
  have hc (a : Mode) : a.code.positive=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.positive,hc,ih,Bool.and_self]

private theorem scan_positive (key : Reg) (advance : Code) (ha : advance.positive=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).positive=true) :
    (scan key advance branches).positive=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.positive,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_positive (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).positive=true) : (Indexing.lookup idx branches).positive=true := by
  have ha : (Indexing.advance idx).positive=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.positive,scan_positive _ _ ha _ hb,Bool.and_self]

/-- Positive signs for every packet mode and selector dispatch branch. -/
theorem ownedPacket_positive (n b h K s : ℕ) : (ownedPacket n b h K s).positive=true := by
  have dp : (scatterPacket n b h K s).positive=true := by
    unfold scatterPacket dispatch
    apply lookup_positive
    intro k
    apply lookup_positive
    intro i
    simp only [ownerCode,Code.positive,mode_program_positive,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.positive,dp,mode_program_positive,
    show startPacket.positive=true by decide,show decodeOwner.positive=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
open private singleTail from OAI.Fused.B0222

private theorem positive_of_unsigned {c : Code} (hc : c.unsigned = true) : c.positive = true := by
  induction c <;> simp_all [Code.unsigned,Code.positive]

/-- Every event of the compiled group traversal, including the local binary
guesses in its packet and singleton rows, has positive sign. -/
theorem ownedGroups_positive (n b h K s : ℕ) : (ownedGroups n b h K s).positive=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).positive && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).positive))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).positive=true := by
    change (true && (Owned.packetFilter n).positive) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).positive=true := by
    change (true && (true && (singleTail n).positive)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).positive=true :=
    positive_of_unsigned (Constants.literal_unsigned _).1
  have pa : (OwnedRowSetup.parameters n b h K s).positive=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.positive,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).positive=true := by
    simp only [LocalRow.pushLiteral,Code.positive,lit,show (LocalRow.push 58).positive=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.positive,pc,sc,pa,
    ownedPacket_positive,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
