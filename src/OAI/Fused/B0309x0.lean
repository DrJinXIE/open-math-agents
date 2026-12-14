-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0296
import OAI.Fused.B0254
import OAI.Fused.B0250
import OAI.Fused.B0236x3
import OAI.Fused.B0297x0
import OAI.Fused.B0179

-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacket
section
/-! # Native scatter of an actual selected cube packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Initialize the packet-bank cursor and the constant needed by both scatter calls. -/
def startPacket : Code := .block [.copy 38 24,.constant 59 1]

/-- The first call copies the complete common selector into its reserved prefix. -/
def copySelectors (n K h : ℕ) : Code :=
  .seq startPacket (program (List.replicate (selectorWidth n K h) .selector))

private theorem selectorModes (u : Selector n K h) :
    (selectorPositions u).map (fun p => p.digit.mode) = List.replicate (selectorWidth n K h) .selector := by
  simp only [selectorPositions,List.map_ofFn,Function.comp_def,Position.digit,Digit.mode,List.ofFn_const]

/-- The reserved selector prefix has one position per selector digit. -/
theorem selectors_advance (u : Selector n K h) (c : Cursor) :
    advance (selectorPositions u) c = ⟨c.selector+selectorWidth n K h,c.crossing,c.dest+selectorWidth n K h⟩ := by
  rw [advance_counts]
  let bs := List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j
  have eq : selectorPositions u = bs.map Position.selector := by simp [selectorPositions,bs,Function.comp_def]
  have fields (l : List Bool) : (l.map Position.selector).filterMap Position.selectorBit = l ∧
      (l.map Position.selector).filterMap Position.crossBit = [] := by
    induction l with
    | nil => exact ⟨rfl,rfl⟩
    | cons b l ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]
  rw [eq,(fields bs).1,(fields bs).2]
  simp [bs]

/-- Copy the selector from routed source words before the ordinary selector reader decodes its radix index. -/
theorem copySelectors_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (c : Cursor) (r : Bank w) (m : Memory w)
    (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing) (base : r 24 = word w c.dest)
    (input : Prepared src (selectorPositions u) c m) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (image (selectorPositions u) c.dest m) ∧
      TraceOK es [] es.length ∧ traceCost es ≤ 4*selectorWidth n K h+3 ∧
      (advance (selectorPositions u) c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let pre := effect false r m startPacket
  have runs := effect_runs pub mac false r m startPacket (by decide)
  have hm : pre.mem = m := rfl
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ps := selectorPositions u
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have rt := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simpa [ds,ps,List.map_map,Function.comp_def] using selectorModes u
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c pre.bank m hc input
  have trace := result_trace ds pre.bank m
  have empty : ds.flatMap Digit.choices = [] := by simp [ds,ps,selectorPositions,Position.digit,Digit.choices]
  have len : ds.length = selectorWidth n K h := by simp [ds,ps,selectorPositions]
  have head : TraceOK pre.trace [] pre.trace.length := by simp [pre,startPacket,Code.block,effect,TraceOK,tick]
  have cost : traceCost pre.trace = 2 := rfl
  refine ⟨tail.bank,pre.trace++tail.trace,?_,?_,?_,ready,?_⟩
  · exact mem ▸ runs.seq (hm ▸ rt)
  · simpa [tail,empty] using head.append trace.1
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre.trace + traceCost tail.trace ≤ _
    dsimp only [tail]
    rw [cost]
    have bound := trace.2
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    have eq := keep j (by simp [hj])
    exact eq.trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])

/-- A fixed table of opcode sequences for every finite selector, axis and owned bit. -/
def scatterPacket (n b h K s : ℕ) : Code :=
  dispatch (fun k i owner => program (bodyModes b s ((selectorOrder n K h).symm k) i owner))

/-- Running the actual finite dispatcher, followed by its selected opcode list, realizes
the prescribed owned packet with exactly the local private bits and the indicated word budget. -/
theorem scatterPacket_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) (r : Bank w) (m : Memory w)
    (c : Cursor) (hc : c.loaded r) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (input : Prepared src (bodyPositions u i owner x z) c m) :
    let ps := bodyPositions u i owner x z
    ∃ t es, Runs pub mac (scatterPacket n b h K s) r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ 2*(Fintype.card (Selector n K h)+(n+1))+4*bodyWidth n b h s+4 ∧
      (advance ps c).loaded t ∧ ∀ j : Reg, j ∉ ([36,37,38,58,60] : List Reg) → t j = r j := by
  intro ps
  let u' := Function.update r (58 : Reg) 0
  have reg : c.loaded u' := by simpa (config := {decide := true}) [u',Cursor.loaded,Function.update] using hc
  let ds := ps.map Position.digit
  let tail := result ds u' m
  have rt := program_run pub mac ds u' m
  have modes : ds.map Digit.mode = bodyModes b s u i owner := by
    simpa [ds,ps,List.map_map,Function.comp_def] using bodyModes_eq u i owner x z
  rw [modes] at rt
  obtain ⟨ready,mem,keep⟩ := result_image src ps c u' m reg input
  obtain ⟨trace,cost⟩ := result_trace ds u' m
  let k := selectorOrder n K h u
  let pre := List.replicate (dispatchTicks k i owner) (tick w)
  have head : TraceOK pre [] pre.length := by simp [pre,TraceOK,tick]
  have repCost (j : ℕ) : traceCost (List.replicate j (tick w)) = j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change 1+traceCost (List.replicate j (tick w)) = j+1
      omega
  have headcost : traceCost pre = dispatchTicks k i owner := repCost _
  have len : ds.length = bodyWidth n b h s := by simp [ds,ps,bodyPositions]
  refine ⟨tail.bank,pre++tail.trace,?_,?_,?_,ready,?_⟩
  · apply (dispatch_iff _ _ _ hc.2.2.2 fit).mpr
    refine ⟨k,i,owner,key,place,side,tail.trace,rfl,?_⟩
    have ht : tail.mem = image ps c.dest m := mem
    rw [← ht]
    simpa only [k,Equiv.symm_apply_apply] using rt
  · simpa [tail] using head.append trace
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + traceCost tail.trace ≤ _
    have h := dispatchTicks_le k i owner
    rw [headcost]
    dsimp only [tail]
    rw [len] at cost
    omega
  · intro j hj
    simp at hj
    simpa [u',Function.update,hj] using keep j (by simp [hj])

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketInverse
section
/-! # Recovering owned private choices from an actual packet return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- At fixed, valid decoded keys the returning native traces are exactly the realizations of
the physical packet's fixed source modes. All operand loads and branches before the realization
are forced. -/
theorem scatterPacket_iff (u : Selector n K h) (i : Fin (n+1)) (owner : Bool)
    (r : Bank w) (m : Memory w) (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    {es t mt} :
    Runs pub mac (scatterPacket n b h K s) r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = bodyModes b s u i owner ∧
        let e := result ds (Function.update r (58 : Reg) 0) m
        es = List.replicate (dispatchTicks (selectorOrder n K h u) i owner) (tick w) ++ e.trace ∧
          t = e.bank ∧ mt = e.mem := by
  rw [scatterPacket,dispatch_iff _ _ _ one fit]
  let k := selectorOrder n K h u
  have keyfit (k' : Fin (Fintype.card (Selector n K h))) : k'.val < 2^w :=
    k'.isLt.trans ((le_max_left ..).trans_lt fit)
  have ifit (i' : Fin (n+1)) : 2^i'.val < 2^w :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) i'.isLt.le).trans_lt ((le_max_right ..).trans_lt fit)
  have ofit (bit : Bool) : bit.toNat < 2^w :=
    bit.toNat_le.trans_lt ((Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt fit))
  constructor
  · rintro ⟨k',i',bit,hk,hi,hbit,fs,rfl,hr⟩
    have ek : k' = k := by
      apply Fin.ext
      simpa only [word_val _ _ (keyfit k'),word_val _ _ (keyfit k)] using congrArg Fin.val (hk.symm.trans (show r 43 = word w k.val from key))
    have ei : i' = i := by
      apply Fin.ext
      apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
      simpa only [word_val _ _ (ifit i'),word_val _ _ (ifit i)] using congrArg Fin.val (hi.symm.trans place)
    have eo : bit = owner := by
      have val := congrArg Fin.val (hbit.symm.trans side)
      change (word w bit.toNat).val = (word w owner.toNat).val at val
      rw [word_val _ _ (ofit bit),word_val _ _ (ofit owner)] at val
      cases bit <;> cases owner <;> simp_all
    subst k'
    subst i'
    subst bit
    rw [show (selectorOrder n K h).symm k = u from Equiv.symm_apply_apply ..] at hr
    obtain ⟨ds,hm,htr,ht,hm'⟩ := program_run_inv _ hr
    exact ⟨ds,hm,congrArg (_++·) htr,ht,hm'⟩
  · rintro ⟨ds,hm,rfl,rfl,rfl⟩
    refine ⟨k,i,owner,key,place,side,_,rfl,?_⟩
    simpa only [k,Equiv.symm_apply_apply,hm] using
      program_run pub mac ds (Function.update r (58 : Reg) 0) m

/-- The entire native realization, including every chronological probe and local guess,
is unique for a prescribed stream of private bits. -/
theorem scatterPacket_unique {u : Selector n K h} {i : Fin (n+1)} {owner : Bool} {r : Bank w} {m : Memory w}
    (one : r 59 = 1) (key : r 43 = word w (selectorOrder n K h u).val)
    (place : r 44 = word w (2^i.val)) (side : r 45 = wordBit w owner)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) {es fs t t' mt mt'}
    (run : Runs pub mac (scatterPacket n b h K s) r m es t mt)
    (run' : Runs pub mac (scatterPacket n b h K s) r m fs t' mt')
    (eq : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨ds,hm,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run
  obtain ⟨xs,hx,rfl,rfl,rfl⟩ := (scatterPacket_iff u i owner r m one key place side fit).mp run'
  have hds := (result_trace ds (Function.update r (58 : Reg) 0) m).1.2.1
  have hxs := (result_trace xs (Function.update r (58 : Reg) 0) m).1.2.1
  simp only [List.flatMap_append,List.append_cancel_left_eq,hds,hxs] at eq
  obtain rfl := choices_injective (hm.trans hx.symm) eq
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPadding
section
/-! # Exact native check of all padding owned by the executing team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter Finset

/-- A single owned endpoint stages the actual metadata and verifies its unused interval. -/
def endpoint (side : Bool) : Code :=
  .seq (ownerStep side) (.ifEq 33 29 (.seq (cacheStep side) bits) .nop)

/-- Complete finite instruction fragment from the published frame. -/
def verify : Code := .seq setup (forPairs endpoint)

/-- This fixed constant covers the two metadata stages, owner branch and bit-loop initialization. -/
def overhead := 64

/-- The physical time is linear in the number of candidate pairs plus actual assigned slots. -/
def Layout.budget (l : Layout) (m : ℕ → ℕ) :=
  setup.slots+2+l.count*(2*overhead+2)+bitCost*∑ i ∈ range l.count, (l.assigned m i false+l.assigned m i true)

private theorem keptReady {l : Layout} {a b : NatState} (h : l.Ready a) (keep : Kept a.reg b.reg) : l.Ready b := by
  unfold Layout.Ready at *
  repeat' apply And.intro
  all_goals exact (keep _ (by decide) (by decide)).trans (by tauto)

private theorem branch {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {x y : Reg} {s : Bank w} {m : Memory w} {a b : Code} {cost ok post}
    (test : TestRun pub mac (if s x=s y then a else b) s m cost ok post) :
    TestRun pub mac (.ifEq x y a b) s m (1+cost) ok post := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,bound,after⟩ := test.complete good
    exact ⟨_,t,mt,Runs.ifEq run,Nat.add_le_add_left bound _,after⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact test.sound ht

private def good (l : Layout) (before : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  l.owner before i side = l.team → ∀ j < (l.fields before i side).width, before ((l.fields before i side).source j)=0

/-- Nonowned endpoints pay only the owner lookup. Owned endpoints read precisely
their own unused physical slots. All original RAM words survive each test. -/
theorem test_endpoint {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {i : ℕ} (hi : i<l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val=i) :
    TestRun pub mac (endpoint side) s m (overhead+bitCost*l.assigned (readings m) i side)
      (good l (readings m) i side) (fun z => l.Ready z ∧ z.reg 13=i ∧ z.mem=readings m) := by
  let owned := l.owner (readings m) i side = l.team
  let f := l.fields (readings m) i side
  let charge := if owned then (cacheStep side).slots+(2+f.width*bitCost) else 1
  have read := (run_ownerStep pub mac l hi side s m fit ready idx).asTest (by cases side <;> decide)
  apply (read.seq (cb := 1+charge) (ob := good l (readings m) i side) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    obtain ⟨rd,ix,who,mem⟩ := h
    have team : (t 29).val=l.team := by unfold Layout.Ready at rd; tauto
    change (t 33).val = l.owner (readings m) i side at who
    change readings mt = readings m at mem
    have actual : t 33=t 29 ↔ owned := by change _ ↔ _ = _; rw [Fin.ext_iff,who,team]
    apply branch
    by_cases yes : owned
    · rw [ite_eq_left (actual.mpr yes)]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_left yes]
      have fit' : l.Fits w (readings mt) := mem.symm ▸ fit
      have load := (run_cacheStep pub mac l hi side t mt fit' rd ix).asTest (by cases side <;> decide)
      apply (load.seq (cb := 2+f.width*bitCost) (ob := ∀ j < f.width, readings m (f.source j)=0) ?_).mono le_rfl ?_ (fun _ => id)
      · intro u mu h
        obtain ⟨rd',ix',cached,same⟩ := h
        have fm : readings mu=readings m := same.trans mem
        rw [mem] at cached
        have cached' : f.Ready (.ofWords u mu) := cached
        have checked := run_bits pub mac f (fit.bits _ hi _ yes) u mu cached'
        refine checked.mono le_rfl (by rw [fm]) ?_
        rintro z ⟨keep,hmem⟩
        exact ⟨keptReady rd' keep,(keep 13 (by decide) (by decide)).trans ix',hmem.trans fm⟩
      · simp [good,f,show l.owner (readings m) i side = l.team from yes]
    · rw [ite_eq_right (fun h => yes (actual.mp h))]
      change TestRun _ _ _ _ _ (if owned then _ else _) _ _
      rw [ite_eq_right yes]
      have pass := ((Code.nop.runFixed pub mac t mt trivial).asTest (by decide))
      refine pass.mono le_rfl (by simp [good,show l.owner (readings m) i side ≠ l.team from yes]) ?_
      rintro z rfl
      exact ⟨rd,ix,mem⟩
  · by_cases yes : owned
    · simp only [charge,yes,ite_true,Layout.assigned,show l.owner (readings m) i side = l.team from yes,f]
      rw [Nat.mul_comm bitCost]
      cases side <;> change _ ≤ 64+_ <;> norm_num [ownerStep,cacheStep,Code.block,Code.slots] <;> omega
    · simp [charge,yes,Layout.assigned,show l.owner (readings m) i side ≠ l.team from yes]
      cases side <;> decide

/-- The complete instruction table accepts exactly when both ends of every owned
padding slot are zero, within the explicit candidate-and-assigned-slot time. -/
theorem test_verify {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    TestRun pub mac verify s m (l.budget (readings m)) (l.Valid (readings m)) (fun z => z.mem=readings m) := by
  intro l
  let stable (z : NatState) := l.Ready z ∧ z.mem=readings m
  let costs i side := overhead+bitCost*l.assigned (readings m) i side
  have init := (run_setup pub mac s m frame atFrame header).asTest (by decide)
  apply (init.seq (cb := pairBudget l.count costs) (ob := l.Valid (readings m)) (Q := fun z => z.mem=readings m) ?_).mono ?_ (by simp) (fun _ => id)
  · intro t mt h
    refine (test_forPairs pub mac endpoint l.count costs (good l (readings m)) stable ?_ ?_ ?_ t mt h).mono le_rfl Iff.rfl (fun _ hz => hz.1.2)
    · intro z hz; exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2.2.2.2.1⟩
    · intro z v hz; refine ⟨?_,hz.2⟩
      simpa (config := {decide := true}) [Layout.Ready] using hz.1
    · intro i hi side u mu h ix
      have mem := h.2
      change readings mu = readings m at mem
      have pass := test_endpoint pub mac l hi side u mu (mem.symm ▸ fit) h.1 ix
      rw [mem] at pass
      exact pass.mono le_rfl Iff.rfl (fun _ z => ⟨⟨z.1,z.2.2⟩,z.2.1⟩)
  · exact (Nat.add_le_add_left (pairBudget_le l.count overhead bitCost costs (l.assigned (readings m)) (fun _ _ _ => le_rfl)) _).trans_eq (by simp [Layout.budget,Nat.add_assoc])

/-- The verifier has no branching instructions that introduce choices or signed factors. -/
theorem verify_unsigned : verify.unsigned = true := by decide

/-- Its native rows have at most one complete return trace, including all guard events. -/
theorem verify_deterministic : verify.deterministic = true := by decide

/-- A complete successful physical scan has a unique positive trace. Every event
consumes the empty choice string. The returned memory is exactly its original image. -/
theorem verify_iff_unique {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (header : HeaderFits w frame (readings m))
    (fit : (Layout.fromFrame frame (readings m)).Fits w (readings m)) :
    let l := Layout.fromFrame frame (readings m)
    l.Valid (readings m) ↔ ∃! es, ∃ t mt, Runs pub mac verify s m es t mt ∧
      traceCost es ≤ l.budget (readings m) ∧ readings mt = readings m ∧
      ∀ v ∈ es, v.choices = [] ∧ v.sign = .plus := by
  intro l
  have test := test_verify pub mac s m frame atFrame header fit
  constructor
  · intro good
    obtain ⟨es,t,mt,run,time,mem⟩ := test.complete good
    refine ⟨es,⟨t,mt,run,time,mem,?_⟩,?_⟩
    · exact run.unsigned_events verify_unsigned
    · rintro other ⟨u,mu,h,_,_,_⟩
      exact (h.unique_of_deterministic verify_deterministic run).1
  · rintro ⟨es,⟨t,mt,run,_,_,_⟩,_⟩
    exact (test.sound run).1

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingCost
section
/-! # Charging the actual native padding tests to the owned groups

Each checked suffix is contained in its bin's fixed capacity. At most two
endpoint traversals can charge the same padded slot to the same coordinate group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Finset RoutingISA

variable {Team : Type*} {n d blocks b h K s : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- For a real team the sum of all native bit-loop lengths is bounded by twice
the raw group load assigned to that team, including pairs with colocated ends. -/
theorem TailHeader.assigned_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    (∑ k ∈ range l.count, (l.assigned mem k false + l.assigned mem k true)) ≤
      2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0 := by
  let P := Label (n+1) d × Label (n+1) d
  let key (p : P) := code p.1 * d^(n+1) + code p.2
  let S := blocks*(h*b)
  let charge (p : P) (g : Fin d) := if number (group g) = l.team ∧ (p.1 i = g ∨ p.2 i = g) then S else 0
  let eqv : P ≃ Fin l.count := ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by simp [Layout.count,header.alphabet.1]))
  have value (p : P) : (eqv p).val = key p := by
    change code p.2 + d^(n+1)*code p.1 = code p.1*d^(n+1)+code p.2
    ac_rfl
  have endpoint_le (p : P) (side : Bool) : l.assigned mem (key p) side ≤ ∑ g, charge p g := by
    by_cases own : l.owner mem (key p) side = l.team
    · have cap : (l.fields mem (key p) side).width ≤ S := by
        simp [Layout.fields,Layout.stride,header.banks.1,header.banks.2.1,S]
      let g := if side then p.2 i else p.1 i
      have hs : number (group g) = l.team := (header.owner_eq p.1 p.2 side).symm.trans own
      have hit : p.1 i = g ∨ p.2 i = g := by cases side <;> simp [g]
      rw [Layout.assigned,ite_eq_left own]
      have one := Finset.single_le_sum (f := charge p) (fun g _ => Nat.zero_le _) (mem_univ g)
      exact cap.trans (by simpa only [charge,hs,hit,and_self,ite_true] using one)
    · simp [Layout.assigned,own]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p : P, (l.assigned mem (key p) false + l.assigned mem (key p) true) :=
      (Fintype.sum_equiv eqv _ _ (fun p => by rw [value])).symm
    _ ≤ ∑ p : P, 2 * ∑ g, charge p g := by
      apply sum_le_sum
      intro p _
      exact (Nat.add_le_add (endpoint_le p false) (endpoint_le p true)).trans_eq (two_mul _).symm
    _ = _ := by
      rw [← mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro g _
      by_cases own : number (group g) = l.team
      · simp only [own,ite_true]
        rw [Fintype.sum_prod_type]
        simp [charge,own,groupRaw,S]
      · simp [charge,own]

/-- The complete native verification budget is linear in candidate pairs and the
physical raw load on this team. -/
theorem TailHeader.budget_le_raw (header : TailHeader i group number t l mem used blocks b h K s) :
    l.budget mem ≤ setup.slots+2+l.count*(2*overhead+2)+
      bitCost * (2 * ∑ g : Fin d, if number (group g) = l.team then groupRaw (blocks*(h*b)) i g else 0) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left bitCost header.assigned_le_raw) _

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingFit
section
/-! # Word bounds for the true physical padding scan

The used-width cap and the two actual reserved bank extents bound every
executed address calculation. Packet divisors are needed only inside a
nonempty suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open Physical Physical.Owned HostAddress HostScatter Tally VPVNP.MotifBase
open private key_lt key_surj from OAI.Fused.B0297x0

variable {Team : Type*} {n d blocks b h K s w : ℕ} {i : Fin (n+1)} {group : Fin d → Team}
  {number : Team ↪ ℕ} {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- Extents of the actual allocated arrays at word width w. -/
structure PhysicalRoom (l : Layout) (w n d blocks b h K s : ℕ) : Prop where
  /-- Unsigned terminal pair counter. -/
  pairs : l.count < 2^w
  /-- The entire common stride fits as one computed word. -/
  stride : blocks*(h*b) < 2^w
  /-- One owner word per alphabet symbol. -/
  owners : l.owners+d ≤ 2^w
  /-- One occupied width per product pair. -/
  widths : l.widths+l.count ≤ 2^w
  /-- Three packet-address fields per product pair. -/
  triples : l.triples+3*l.count ≤ 2^w
  /-- Full uniform singleton reservation. -/
  singles : l.singles+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ 2^w
  /-- Full globally indexed packet reservation. -/
  packets : l.packets+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w

private theorem physical_address_lt (room : PhysicalRoom l w n d blocks b h K s)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) (side : Bool) :
    address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
      l.singles (code u) (code v) j.val side < 2^w := by
  rw [address_eq_split]
  cases e : splitSlot n d blocks (h*b) ((u,v),j) with
  | inr z =>
    have lim := Nat.mul_le_mul_right (blocks*(h*b)) (key_lt z.1.val.1 z.1.val.2)
    rw [Nat.succ_mul] at lim
    have jj := z.2.isLt
    have fit := room.singles
    simp only
    omega
  | inl z =>
    obtain ⟨p,x,k⟩ := z
    let sym := p.1.1 (0 : Fin (n+1))
    let trial := (packetRowEquiv 0 sym).symm ⟨p,rfl⟩
    have he : (packetRowEquiv 0 sym trial).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
    have hi := trialPacketIndex_lt 0 sym trial.val
    rw [trialPacketIndex_eq 0 sym trial,he] at hi
    have lim := Nat.mul_le_mul_right (bankWidth n b h K s) hi
    rw [Nat.succ_mul] at lim
    have slot := (demandOffset_range (K := K) (x,side) k).2
    have bound : demandOffset n b h K (x,side) k < bankWidth n b h K s := by unfold bankWidth; omega
    have fit := room.packets
    simp only
    omega

/-- Every actual native word and bit-source address fits, derived from the true
pair-directory readout, the occupied-width cap and the physical bank allocation. -/
theorem TailHeader.fits_of_room (header : TailHeader i group number t l mem used blocks b h K s)
    (hd : 0 < d) (room : PhysicalRoom l w n d blocks b h K s)
    (occupied : ∀ k < l.count, used k ≤ blocks*(h*b)) : l.Fits w mem := by
  have stride : l.stride = blocks*(h*b) := by simp [Layout.stride,header.banks.1,header.banks.2.1]
  have widths (k : ℕ) (hk : k < l.count) : mem (l.widths+k) ≤ l.stride := by
    rw [header.widths k hk,stride]
    exact occupied k hk
  refine ⟨header.alphabet.2.1 ▸ hd,header.alphabet.2.2 ▸ pow_pos hd _,header.alphabet.1 ▸ pow_pos hd _,
    room.pairs,stride ▸ room.stride,?_,?_,?_,widths,?_⟩
  · intro k _ side
    have modlt := Nat.mod_lt (l.label k side / l.place) (header.alphabet.2.1 ▸ hd : 0 < l.groups)
    exact (Nat.add_lt_add_left modlt _).trans_le (header.alphabet.2.1 ▸ room.owners)
  · intro k hk; exact (Nat.add_lt_add_left hk _).trans_le room.widths
  · intro k hk; have := room.triples; omega
  · intro k hk side _
    obtain ⟨u,v,rfl⟩ := key_surj (show k < d^(n+1)*d^(n+1) by simpa [Layout.count,header.alphabet.1] using hk)
    let key := code u*d^(n+1)+code v
    let f := l.fields mem key side
    have start : f.start = used key := header.widths key hk
    have width : f.width = blocks*(h*b)-used key := by
      simp [f,Layout.fields,header.widths key hk,stride]
    have cap := occupied key hk
    have src (j : ℕ) (hj : j < f.width) : f.source j < 2^w := by
      rw [width] at hj
      let ord : Fin (blocks*(h*b)) := ⟨used key+j,by omega⟩
      exact (header.source_eq u v side j).trans_lt (physical_address_lt room u v ord side)
    have bc : f.bc = h*b := header.banks.2.1
    have positive (hw : 0 < f.width) : 0 < f.bc := by
      rw [width] at hw; rw [bc]; by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hw
    change f.Fits w
    refine ⟨?_,?_,fun _ => ?_,fun _ hw => positive hw,?_,?_,src⟩
    · rw [start,width]; have := room.stride; omega
    · change 0+f.width ≤ 2^w; rw [width]; have := room.stride; omega
    · change l.stride < 2^w; rw [stride]; exact room.stride
    · intro j hj packet
      have bound := src j hj
      rw [BitFields.source,ite_eq_right packet] at bound
      have pos : 0 < bankWidth n b h K s := by
        have q := (demandOffset_range (K := K) ((0 : Vertex n),false) (⟨0,bc ▸ positive (Nat.zero_lt_of_lt hj)⟩ : Fin (h*b))).2
        unfold bankWidth; omega
      have bw : f.bankWidth = bankWidth n b h K s := header.banks.2.2.1
      have le := Nat.le_mul_of_pos_right (f.first+(f.start+j)/f.bc) (bw ▸ pos : 0 < f.bankWidth)
      omega
    · intro packet hw
      have bound := src 0 hw
      rw [BitFields.source,ite_eq_right packet] at bound
      have le := Nat.le_mul_of_pos_right (2*f.vertex+f.side) (positive hw)
      omega

end Cube.Padding

end BorderVNP
end Computability
end OAI
end
