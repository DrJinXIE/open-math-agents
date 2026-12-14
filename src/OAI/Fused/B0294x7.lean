-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.TransmissionJointReads
import OAI.Fused.B0283x0
import OAI.Fused.B0284x0
import OAI.Fused.B0270x1
import Mathlib.SetTheory.Cardinal.Finite
import OAI.Fused.B0281x1
import OAI.Fused.B0294x2
import OAI.Fused.B0238
import OAI.Fused.B0250
import OAI.Fused.B0233x2
import OAI.Fused.B0261x6

-- SOURCE OAI.Computability.BorderVNP.TransmissionJointInstall
section
/-! # Compatibility of the joint physical input with each native striped reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins

variable {D : Packing.Directory.Layout} {start a team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- Installing the requested serialized public payload over the jointly constructed
processor fields recovers exactly the existing physical fields, including the other
stripe, the common program prefix and all private tail words. -/
theorem JointImage.stripe_install_eq (im : JointImage D start a boot geom bootBits geomBits strings team F)
    (first : Bool) (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) :
    target.install F xs = F := by
  have keep (p : Fin L.processors) : target.literal xs p.val (F.literal p) = F.literal p := by
    apply List.ext_getElem
    · exact target.literal_length ..
    · intro j _ hj
      simp only [GeometryAdvice.Stripe.literal,List.getElem_ofFn]
      split
      next hit =>
        let t := j-target.offset
        have ht : t < target.width := by dsimp only [t]; omega
        let i : Fin xs.length := ⟨p.val*target.width+t, hit.2.2⟩
        have hp : i.val/target.width = p.val := by
          simp only [i,Nat.mul_comm p.val target.width,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
        have hj' : target.offset+i.val%target.width = j := by
          dsimp only [i]
          rw [Nat.mul_comm p.val target.width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
          dsimp only [t]; omega
        let p' : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
        have eq : p' = p := Fin.ext hp
        have read := im.stripe_get first target xs pick pos cap i
        change (F.literal p')[target.offset+i.val%target.width]? = some xs[i.val] at read
        rw [eq,hj',List.getElem?_eq_getElem hj,Option.some_inj] at read
        exact read.symm
      next => rfl
  cases F
  unfold GeometryAdvice.Stripe.install
  congr 1
  exact funext keep

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderWords
section
/-! # Multiplicity and runtime after scheduling the transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The finite words indexed by the actual locally shared slots that pass every
remote source/link comparison. Intermediate memories are obtained by the canonical
decoder; the predicate contains no machine-run or permittedness hypotheses. -/
def SenderWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  {b : Fin (choiceOffset rows team count) → Bool // ∀ i < count,
    (rows i).senderMatches team pub (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i)}

/-- The checked scheduler and destination allocations reduce the finite assignment
domain to the explicit physical sender comparisons. Each passing word has exactly
one history, realizes its decoded memory fold with positive signs, and pays only for
incident bits in addition to the public directory scan. -/
theorem scheduled_sender_equiv {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (a : Schedule f width pub m)
    (spans : ∀ i < (directoryFrame pub m 13).val, ScheduledRange f width (rows i))
    (kind : ∀ i < (directoryFrame pub m 13).val, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < (directoryFrame pub m 13).val,
      (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < (directoryFrame pub m 13).val,
      (rows i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (rows i).source.val+(rows i).width.val ≤ 2^w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) count ∧
      traceCost (E b).val.1 ≤ 256*(1+count+∑ i ∈ Finset.range count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have hs := allTableArithmetic rows team a ht count spans sep
  have ok (b : SenderWords rows pub m) :
      ∀ i < count, (rows i).allowed team pub (tableMemory rows team pub m
        (decodeChoices rows team (List.ofFn b.val)) i) (decodeChoices rows team (List.ofFn b.val) i) :=
    fun i hi => (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mpr (b.property i hi)
  let H (b : Fin (choiceOffset rows team count) → Bool) := List.ofFn b
  have round (b : Fin (choiceOffset rows team count) → Bool) :
      tableChoiceBits rows team (decodeChoices rows team (H b)) count = H b :=
    tableChoiceBits_decodeChoices rows team (H b) List.length_ofFn
  let equiv : SenderWords rows pub m ≃ PermittedWords rows pub m := Equiv.subtypeEquivRight fun b => by
    constructor
    · intro matchBits
      exact ⟨decodeChoices rows team (H b), ok ⟨b,matchBits⟩, round b⟩
    · rintro ⟨bits,permit,stream⟩ i hi
      apply (table_allowed_iff_senderMatches rows team a ht count spans kind sep sourceFit _ hi).mp
      rw [← stream]
      exact (decodeChoices_allowed rows team pub m bits count i hi).mpr (permit i hi)
  obtain ⟨E, guesses⟩ := table_return_equiv rows pub macros m s table hs
  refine ⟨equiv.trans E, fun b => ?_⟩
  have stream := guesses (equiv b)
  change (E (equiv b)).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val at stream
  obtain ⟨mem,cost,signs⟩ := table_return_effects rows pub macros m s
    (decodeChoices rows team (H b.val)) (table _) (ok b) (E (equiv b)) (stream.trans (round b.val).symm)
  exact ⟨stream,mem,cost.trans (directory_tick_bound ..),signs⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionImageReturns
section
/-! # Physical transmission histories for the actual scheduler image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- On the physical table constructed by the scheduler, returns of the complete
transmission program are in bijection with the locally guessed slot words whose
remote sends match the true source and link words. The scheduler image supplies
the directory reads and every endpoint address calculation. -/
theorem image_sender_equiv {w : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count,
      (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count,
      (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count,
      (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
        (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    ∃ E : SenderWords rows pub m ≃ TableReturn pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
      (E b).val.2.2 = tableMemory rows team pub m (decodeChoices rows team (List.ofFn b.val)) l.count ∧
      traceCost (E b).val.1 ≤ 256*(1+l.count+∑ i ∈ Finset.range l.count, (rows i).incident team) ∧
      ∀ e ∈ (E b).val.1, e.sign = .plus := by
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  have a := Schedule.of_table image al pub hf loaded f frame fit teams capacity
  have h := scheduled_sender_equiv rows pub macros m s a
    (fun _ hi => ScheduledRange.of_table image al rowsFit initial f teams (inside hi))
    (fun _ hi => tableRange_valid_kind image al rowsFit initial (inside hi))
    (fun i hi => sep i (inside hi)) (fun i hi => sourceFit i (inside hi))
    (image_directory image al pub hf loaded directory)
  simpa only [count] using h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderCount
section
/-! # Counting histories when the physical sender words are read-only -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- A protected origin and exterior region make the acceptance of the sender comparisons
independent of the locally guessed slots. Hence either all fixed-width words return,
one history per word, or the physical source/link comparison rejects them all. -/
theorem senderWords_card {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w)
    (m : Memory w) (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (protectedReads : ∀ k < (directoryFrame pub m 13).val,
      (rows k).selected (directoryFrame pub m 0) = some (some .sendData) → ∀ j < (rows k).width.val,
        ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
          (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    Nat.card (SenderWords rows pub m) =
      if ∀ i < count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team count else 0 := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  let WordBits := Fin (choiceOffset rows team count) → Bool
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using frame.1
  have iffCheck (b : WordBits) (i : ℕ) (hi : i < count) :
      (rows i).senderMatches team pub
        (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i) ↔
        (rows i).senderMatches team pub m :=
    table_senderMatches_stable rows team pub m _ i frame fit ht
      (fun j hj => sep j (hj.trans hi)) (peer i hi) (protectedReads i hi)
  dsimp only
  by_cases ok : ∀ i < count, (rows i).senderMatches team pub m
  · rw [ite_eq_left ok]
    let allWords : WordBits ≃ SenderWords rows pub m := {
      toFun := fun b => ⟨b, fun i hi => (iffCheck b i hi).mpr (ok i hi)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr allWords, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right ok]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun b => ok (fun i hi => (iffCheck b.val i hi).mp (b.property i hi))⟩)

/-- The same all-or-none count on native returning traces of the constructed schedule.
In the passing case every history has positive sign and its private slot assignment is
recorded exactly once by `image_sender_equiv`. -/
theorem image_return_card {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count, (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count, (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count, (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
      (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w)
    (protectedReads : ∀ k < l.count,
      (tableRange l m k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (tableRange l m k).width.val, ∀ i < k,
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).source.val+j) ∧
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    Nat.card (TableReturn pub macros s m) =
      if ∀ i < l.count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team l.count else 0 := by
  obtain ⟨E, _⟩ := image_sender_equiv image al rowsFit initial pub macros s hf loaded f frame fit teams capacity
    directory sep sourceFit
  rw [← Nat.card_congr E]
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  simpa only [count] using senderWords_card (tableRange l m) pub m frame fit
    (fun i hi => sep i (inside hi))
    (fun _ hi => (ScheduledRange.of_table image al rowsFit initial f teams (inside hi)).second)
    (fun i hi => protectedReads i (inside hi))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRouteChecks
section
/-! # The padding and relay checks on the scheduler's actual table image

Both read-only checks consume the memory produced by the preceding interval and
offset passes. The word-level relay room follows from the two oriented leg lengths
and the allocated arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

variable {w : ℕ}

/-- On the allocated scheduling image the actual padding and relay scans have the
physical Boolean tests as their complete and sound conditions. Every return preserves
the complete external memory, including the received common broadcast. -/
theorem route_checks {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) before) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    let width := tableWidth l row teams
    let len := fun x y => l.partnerLength row x f.team y
    NativeLinkCheck pub mac (.seq checkPadding checkRelays) s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
        relayCheckCost l.teams len)
      ((∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) ∧
        RelayChecks l.teams len (readings pub) (readings m) f.team) := by
  intro width len
  have atFrame := image.broadcast_of_ordered ordered hf im
  have a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  have chk := checkPadding_schedule f pub mac s m atFrame fit width a.table a.pair a.capacity
  apply chk.seq
  intro t
  have fld (j : ℕ) (hj : j ≤ 20) : readings m (l.frame+j) = before (l.frame+j) :=
    image.before_records ordered (by have := ordered.frame; omega)
  have state : l.frameFields (readings m) := by
    simpa only [TableLayout.frameFields,fld 1 (by decide),fld 12 (by decide),fld 13 (by decide),
      fld 16 (by decide),fld 17 (by decide),fld 18 (by decide),fld 20 (by decide)] using loaded
  have relay := checkRelays_test pub mac al row t m rowsFit hf state atFrame.1 (fit.own.trans_eq teams)
    image.widths (image.relayRooms al (readings pub) hf loaded f atFrame fit capacity)
  have keep {z : Bank w} {mz : Memory w} (h : RelayState l (readings m) f.team l.teams (.ofWords z mz)) : mz = m :=
    funext fun i => Fin.ext (congrFun h.2.1 i)
  constructor
  · intro valid
    obtain ⟨es,z,mz,run,ct,post⟩ := relay.complete valid
    exact ⟨es,z,keep post ▸ run,ct⟩
  · intro es z mz run
    obtain ⟨valid,post⟩ := relay.sound run
    exact ⟨keep post,valid⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRoute
section
/-! # All four native routing stages, including every locally guessed slot

The finite word program constructs its own scheduling tables, checks actual relay and
padding bits, then transmits the ranges. The complete path family retains the local
choice string, exact destination writes and its charged cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

/-- The deterministic table construction and both incident physical tests. -/
def routeBeforeTransmit : Code := .seq scheduleTable (.seq checkPadding checkRelays)

private theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable def joinRoute {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m pre t mt}
    (setup : Runs pub mac routeBeforeTransmit s m pre t mt) :
    TableReturn pub mac t mt ≃ Returns route pub mac s m := by
  let f (p : TableReturn pub mac t mt) : Returns route pub mac s m :=
    ⟨(pre++p.val.1,p.val.2),route_iff.mpr (setup.seq p.property)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b eq
    have same : (pre++a.val.1,a.val.2) = (pre++b.val.1,b.val.2) := congrArg Subtype.val eq
    obtain ⟨head,tail⟩ := Prod.mk.inj same
    exact Subtype.ext (Prod.ext (List.append_cancel_left head) tail)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨u,mu,hs,fs,rfl,first,rest⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := setup.unique_of_deterministic (by decide) first
    exact ⟨⟨(fs,z,mz),rest⟩,rfl⟩

/-- Resource conditions on the actual decoded rows after scheduling. All destinations
are allocated beyond the scheduling arrays, and each sent range fits its source. -/
structure RouteRanges (l : TableLayout) (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- The actually selected role writes only to a fitted destination beyond the ordinal array. -/
  destinations : ∀ i < l.count, let r := tableRange l m i
    let self := directoryFrame pub m 0
    ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w
  /-- Source ranges fit their native word addresses. -/
  sources : ∀ i < l.count, let r := tableRange l m i
    r.selected (directoryFrame pub m 0) = some (some .sendData) → r.source.val+r.width.val ≤ 2^w

/-- The two actual checks on the resulting public routing image. -/
def routingChecks (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) (pub : Arg → Word w)
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams) (m : Memory w) : Prop :=
  (∀ v : Fin f.teams, v.val ≠ f.team →
    f.ZeroFrom (readings m) (f.usedPrefix fit (tableWidth l row teams) v) v) ∧
    RelayChecks l.teams (fun x y => l.partnerLength row x f.team y) (readings pub) (readings m) f.team

/-- Complete route cost outside the transmission scan. The latter charges only incident
bits in addition to the row loop. -/
def routeSetupBudget (l : TableLayout) (row : ℕ → TableRow) (f : BroadcastFrame) : ℕ :=
  256*((l.teams+1)^3+l.count+1) +
    (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
      relayCheckCost l.teams (fun x y => l.partnerLength row x f.team y))

/-- End-to-end native routing on the true pre-scheduler memory. The word-level image is
computed by the real scheduler. Failure of either physical validation leaves no returns.
On a valid image there is one real complete return per passing sender/slot word, with
its exact decoded memory and its positive chronological contribution. -/
theorem route_image_returns (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    ∃ es t mt, Runs pub mac scheduleTable s m es t mt ∧ l.Image row (readings m) (readings mt) ∧
      (¬ routingChecks l row f pub fit teams mt → IsEmpty (Returns route pub mac s m)) ∧
      (routingChecks l row f pub fit teams mt → RouteRanges l pub mt →
        let rows := tableRange l mt
        let team := directoryFrame pub mt 0
        ∃ E : SenderWords rows pub mt ≃ Returns route pub mac s m, ∀ b,
          (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val ∧
          (E b).val.2.2 = tableMemory rows team pub mt (decodeChoices rows team (List.ofFn b.val)) l.count ∧
          traceCost (E b).val.1 ≤ routeSetupBudget l row f + 256*(1+l.count+∑ i ∈ range l.count, (rows i).incident team) ∧
          ∀ e ∈ (E b).val.1, e.sign = .plus) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have check := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨es,t,mt,pre,image,?_,?_⟩
  · intro bad
    constructor
    rintro ⟨⟨gs,q,mq⟩,r⟩
    obtain ⟨_,_,_,_,_,setup,_⟩ := Runs.seq_iff.mp (route_iff.mp r)
    obtain ⟨_,_,_,_,_,sched,checks⟩ := Runs.seq_iff.mp setup
    obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) sched
    exact bad (check.sound checks).2
  · intro passed ranges rows team
    obtain ⟨gs,q,checked,cost⟩ := check.complete passed
    have done : Runs pub mac routeBeforeTransmit s m (es++gs) q mt := pre.seq checked
    obtain ⟨E,effects⟩ := image_sender_equiv image al rowsFit initial pub mac q hf loaded f
      (image.broadcast_of_ordered ordered hf im) fit teams capacity
      (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
      (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
      ranges.sources
    refine ⟨E.trans (joinRoute done),?_⟩
    intro b
    obtain ⟨hb,hm,hc,hp⟩ := effects b
    have eq : ((E.trans (joinRoute done)) b).val = ((es++gs)++(E b).val.1,(E b).val.2) := rfl
    have no : (es++gs).flatMap TeamRAM.Event.choices = [] := Pins.noChoices done (by decide)
    have pos := done.positive (by decide)
    rw [eq]
    refine ⟨?_,hm,?_,fun e he => (List.mem_append.mp he).elim (pos e) (hp e)⟩
    · change ((es++gs)++(E b).val.1).flatMap TeamRAM.Event.choices = _
      rw [List.flatMap_append,no,List.nil_append,hb]
    change traceCost ((es++gs)++(E b).val.1) ≤ _
    rw [Transmission.cost_append,Transmission.cost_append]
    exact Nat.add_le_add (Nat.add_le_add ct cost) hc

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
