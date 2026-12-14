-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0269x0
import Mathlib.Data.List.OfFn
import OAI.Fused.B0239
import OAI.Fused.B0250
import OAI.Fused.B0232

-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseRow
section
/-! # Physical choice multiplicities and acceptance tests for one directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private ready_of_allowed from OAI.Fused.B0269x0

variable {w : ℕ}

private theorem choiceBits_eq {row : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    {bits : ℕ → Bool} (hr : rangeBank s = row) (sel : row.selected self = some role) :
    row.choiceBits self bits = optionBits role (s 11).val bits := by
  have hw : row.width = s 11 := (congrArg Range.width hr).symm
  cases role with
  | none => simp [Range.choiceBits, sel, optionBits]
  | some mode => simp [Range.choiceBits, sel, optionBits, Role.prefixBits, hw]

/-- A prescribed permitted row assignment executes with exactly its ordered choice list. -/
theorem directory_step_bits {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      es.flatMap TeamRAM.Event.choices = r.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,bs,low,hf⟩ := Decision.run_bits pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_,?_⟩
  · have hb := Pins.noChoices load (by decide)
    simp only [List.flatMap_append, hb, bs, tick, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    exact (choiceBits_eq hr sel).symm
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

private theorem row_assignment {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits := by
  change Runs _ _ (.seq loadRange (.seq dispatch (.binary .add 5 5 1))) _ _ _ _ _ at r
  cases r with
  | atom ha => cases ha
  | @seq _ _ _ _ ls a ma rs _ _ load tail =>
    obtain ⟨fs,u,ref,_,hr,_,_,hoff,hlow⟩ := loadRange_runs pub macros s m hs.one hs.zero
    obtain ⟨etr,eb,em⟩ := ref.unique_of_deterministic (by decide) load
    subst a; subst ma
    have hrow : rangeBank u = row := by rwa [hs.baseAddr,hs.ordinal,table] at hr
    have hteam := (hlow 0 (by decide) (by decide)).trans hs.team
    have h1 := (hlow 1 (by decide) (by decide)).trans hs.one
    have h0 := (hlow 2 (by decide) (by decide)).trans hs.zero
    cases tail with
    | atom ha => cases ha
    | @seq _ _ _ _ gs v mv is _ _ dispatchRun inc =>
      rw [← decision_code] at dispatchRun
      obtain ⟨role,bits,sel,ok,_,bs,_,_⟩ := Decision.sound decision pub macros u m h1 hoff
        (Range.safeScan safe hrow hteam h1 h0) dispatchRun
      have selected := (Range.role_eq hrow hteam h1 h0).symm.trans sel
      refine ⟨bits,Range.allowed_of_ready safe hrow hteam h1 h0 selected ok,?_⟩
      rw [choiceBits_eq hrow selected]
      simp only [List.flatMap_append, Pins.noChoices load (by decide), Pins.noChoices inc (by decide),
        List.nil_append, List.append_nil,bs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The entire transmission row uses the native instruction table. -/
theorem directory_step_native : ∀ pc, step.program.tag pc = .native := by decide

/-- Every returned directory row decodes a permitted assignment, including the actual
sender comparison. Its trace, register advance, memory and cost agree with replay of
that assignment. -/
theorem directory_step_sound {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧ mt = row.apply self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + row.teamCost self := by
  obtain ⟨bits,ok,bs⟩ := row_assignment hs table safe r
  obtain ⟨fs,u,rr,bf,hr,hc⟩ := directory_step_bits (macros := macros) hs hi table bits ok
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [bf,bs]
  obtain ⟨et,eb,em⟩ := DiagonalResidueRAM.unique_returns directory_step_native rr r he
  exact ⟨bits,ok,em.symm,bs,eb ▸ hr,et ▸ hc⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReady
section
/-!
# Actual bit acceptance on a scheduled native range

The only physical data test beyond the address and allocation conditions is the
sender's equality between the prepared source word and its exterior-link bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The destinations written in each active role fit and do not overlap the routing
frame, prefix table, or oriented-load table. Other regions need no allocation here. -/
def Range.scheduleSeparated (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      ∀ a, scheduleRead (readings pub) (readings m) teams a →
        a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

/-- Every selected role and every genuine in-range offset has safe endpoint arithmetic.
This includes intermediate memory after all earlier updates in this range. -/
theorem Range.arithmeticSafe_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (sep : r.scheduleSeparated self pub m f.teams) : r.arithmeticSafe self pub m := by
  intro mode sel bits j hj t row _ _ _ hjreg
  have h11 : r.bank self 11 = r.width := rfl
  have hk : j ≤ (r.bank self 11).val := h11 ▸ hj.le
  have keep := rangeMemory_keepsSchedule (R := f.teams) mode pub (r.bank self) m bits j hk
    (fun d hd => h11 ▸ (sep mode sel d hd).1)
    (fun addr haddr d hd => h11 ▸ (sep mode sel d hd).2 addr haddr)
  have hjw : j < 2^w := hj.trans r.width.isLt
  apply Role.addressSafe_of_schedule (a.of_keeps keep) span self hs mode sel t row
  simpa only [hjreg, Fin.val_ofNat, Nat.mod_eq_of_lt hjw] using hj

/-- Address of the physical relay bit against which a data sender compares its origin,
computed from the ordinal and the real immutable offset tables. -/
def Range.senderAddress (r : Range w) (pub : Arg → Word w) (m : Memory w) (j : ℕ) : ℕ :=
  let p := readings pub
  let a := readings m
  let me := frameField p a 0
  let R := frameField p a 1
  let ordinal := r.ordinal.val+j
  routedAddress p a me (endpointRelay R me r.teamB.val ordinal) r.teamB.val (ordinal/(R-2))

/-- A sending data row must agree at every bit with the exterior endpoint words chosen
for this contraction. These are the actual fields tested by the native sender. -/
def Range.senderMatches (r : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  r.selected self = some (some .sendData) → ∀ j < r.width.val,
    m (r.source.val+j) = m (r.senderAddress pub m j)

/-- A descriptor with either allowed kind always selects a well-defined action, including
a skipped action when the caller is neither of the two endpoints. -/
theorem Range.selected_of_kind (r : Range w) (self : Word w) (hk : r.kind = 0 ∨ r.kind = 1) :
    ∃ role, r.selected self = some role := by
  change ∃ role : Option Role, (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some role
  split_ifs <;> simp_all

private theorem sender_check {pub : Arg → Word w} {m : Memory w} {r : Range w}
    {self : Word w} {t : Bank w} {j : ℕ} (row : rangeBank t = r)
    (hj : j < r.width.val) (h16 : t 16 = Fin.ofNat _ j)
    (fit : r.source.val+r.width.val ≤ 2^w)
    (sel : r.selected self = some (some .sendData)) (hmatch : r.senderMatches self pub m) :
    m (t 12+t 16).val = m (endpointNat 10 pub t m) := by
  have src : (t 12).val = r.source.val := congrArg (fun (s : Range w) => s.source.val) row
  have peer : (t 10).val = r.teamB.val := congrArg (fun (s : Range w) => s.teamB.val) row
  have ord : (t 15).val = r.ordinal.val := congrArg (fun (s : Range w) => s.ordinal.val) row
  have cursor : (t 16).val = j := by rw [h16, Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  rw [Fin.val_add, src, cursor, Nat.mod_eq_of_lt (by omega), endpointNat_eq]
  simpa only [ord, cursor, peer, Range.senderAddress] using hmatch sel j hj

/-- Concrete table bounds and disjoint destinations imply the exact row acceptance
hypothesis of the native forward interpreter, whenever the prescribed sender check holds. -/
theorem Range.allowed_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (hmatch : r.senderMatches self pub m) (bits : ℕ → Bool) : r.allowed self pub m bits := by
  have safe := r.arithmeticSafe_of_tables a span self hs sep
  obtain ⟨role,select⟩ := r.selected_of_kind self kind
  refine ⟨role,select,?_⟩
  rintro mode rfl j hj t row team one zero cursor
  have harith := safe mode select bits j hj t row team one zero cursor
  cases mode with
  | sendData =>
    rw [rangeMemory_send] at harith ⊢
    exact ⟨harith, sender_check row hj cursor (sourceFit select) select hmatch⟩
  | receiveA | receiveB | dataHere | sharedHere => exact harith

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceMemory
section
/-! # Dependence of physical transmission memory on the chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Only locally shared rows read the private assignment, exactly at their listed offsets. -/
theorem Range.choiceBits_eq_iff (row : Range w) (self : Word w) (a b : ℕ → Bool) :
    row.choiceBits self a = row.choiceBits self b ↔
      (row.selected self = some (some .sharedHere) → ∀ j < row.width.val, a j = b j) := by
  by_cases sel : row.selected self = some (some .sharedHere)
  · simp only [Range.choiceBits, sel, ite_true, true_implies, List.ofFn_inj]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩, fun h => funext fun j => h j j.isLt⟩
  · simp [Range.choiceBits, sel]

/-- Equal chronological choices imply identical partial memory scans of the selected
role. The ignored choice tape of a data row can be arbitrary. -/
theorem Range.rangeMemory_congr_choices {row : Range w} {self : Word w} {mode : Role}
    (sel : row.selected self = some (some mode)) (pub : Arg → Word w) (m : Memory w)
    {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) (k : ℕ)
    (hk : k ≤ row.width.val) :
    rangeMemory mode pub (row.bank self) m a k = rangeMemory mode pub (row.bank self) m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih (Nat.le_of_succ_le hk)]
    cases mode with
    | sharedHere => rw [(row.choiceBits_eq_iff self a b).mp h sel k hk]
    | dataHere | sendData | receiveA | receiveB => rfl

/-- The row memory transformation factors through its finite list of actual choices. -/
theorem Range.apply_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.apply self pub m a = row.apply self pub m b := by
  unfold Range.apply
  cases sel : row.selected self with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode => exact row.rangeMemory_congr_choices sel pub m h _ le_rfl

/-- The address and data-delivery checks also factor through the finite choice list. -/
theorem Range.allowed_congr_choices (row : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → Bool} (h : row.choiceBits self a = row.choiceBits self b) :
    row.allowed self pub m a ↔ row.allowed self pub m b := by
  suffices forward : ∀ x y : ℕ → Bool, row.choiceBits self x = row.choiceBits self y →
      row.allowed self pub m x → row.allowed self pub m y from ⟨forward a b h, forward b a h.symm⟩
  rintro x y eq ⟨role,sel,ok⟩
  refine ⟨role,sel,?_⟩
  intro mode hm j hj t hr ht h1 h0 hj'
  rw [← row.rangeMemory_congr_choices (hm ▸ sel) pub m eq j hj.le]
  exact ok mode hm j hj t hr ht h1 h0 hj'

/-- The fixed row lengths permit the chronological stream to be split uniquely, even
when it contains adjacent rows of length zero. -/
theorem tableChoiceBits_eq_iff (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).choiceBits self (a i) = (rows i).choiceBits self (b i) := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    have len : (tableChoiceBits rows self a k).length = (tableChoiceBits rows self b k).length := by
      rw [tableChoiceBits_length,tableChoiceBits_length]
    constructor
    · intro h i hi
      obtain ⟨earlier,last⟩ := List.append_inj (show
        tableChoiceBits rows self a k ++ (rows k).choiceBits self (a k) =
        tableChoiceBits rows self b k ++ (rows k).choiceBits self (b k) from h) len
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih.mp earlier i hi
      · exact last
    · intro h
      rw [tableChoiceBits, tableChoiceBits, ih.mpr (fun i hi => h i (hi.trans k.lt_succ_self)),
        h k k.lt_succ_self]

/-- Equal chronological streams of the entire directory determine every earlier memory
state, with no hypothesis on unused offsets in the two assignments. -/
theorem tableMemory_eq_of_choices (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {k : ℕ}
    (h : tableChoiceBits rows self a k = tableChoiceBits rows self b k) (i : ℕ) (hi : i ≤ k) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  have agree := (tableChoiceBits_eq_iff rows self a b k).mp h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tableMemory,tableMemory,ih (Nat.le_of_succ_le hi)]
    exact (rows i).apply_congr_choices self pub _ (agree i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionScheduled
section
/-! # The scheduled transmission ranges read from the native table image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The stored pair widths, indexed by team numbers in the physical frame. -/
def tableWidth (l : TableLayout) (row : ℕ → TableRow) {R : ℕ} (teams : R = l.teams)
    (u v : Fin R) : ℕ :=
  l.widthMatrix row (u.cast teams) (v.cast teams)

/-- The actual row popped at the two word cursors, before any payload writes. -/
def tableRange {w : ℕ} (l : TableLayout) (m : Memory w) (i : ℕ) : Range w :=
  rangeAt m (cursorAt (Fin.ofNat _ l.records) 7 i) (cursorAt (Fin.ofNat _ l.ordinals) 1 i)

/-- The checked offset table, physical frame and the two-direction capacity of
each block supply the complete native transmission schedule. -/
theorem Schedule.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    Schedule f (tableWidth l row teams) pub m := by
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al (readings pub) hf loaded
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  exact ⟨im,fit,image.addressTables al (readings pub) hf loaded,tripleFit,pairFit,
    fun v _ => capacity ⟨team,fit.own⟩ v⟩

private theorem addFieldVal {w : ℕ} (base : Word w) (k : ℕ) (h : base.val+k < 2^w) :
    (base + Fin.ofNat _ k).val = base.val+k := by
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^w), Nat.mod_eq_of_lt h]

private theorem cursorVal {w : ℕ} (base stride i : ℕ) (h : base + i*stride < 2^w) :
    (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i).val = base + i*stride := by
  induction i with
  | zero =>
    simp only [cursorAt, zero_nsmul, add_zero, Nat.zero_mul] at h ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | succ i ih =>
    rw [Nat.succ_mul] at h ⊢
    have prior := ih (by omega)
    rw [cursorAt, succ_nsmul, ← add_assoc]
    change (cursorAt (Fin.ofNat _ base : Word w) (Fin.ofNat _ stride) i + Fin.ofNat _ stride).val = _
    rw [addFieldVal _ _ (by omega), prior, Nat.add_assoc]

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

/-- The kind actually loaded by the evaluator is one of the two legal word tags. -/
theorem tableRange_valid_kind {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    (tableRange l m i).kind = 0 ∨ (tableRange l m i).kind = 1 := by
  have kind := (tableRange_fields image al initial hi).1
  have bound := (rowsFit.labels i hi).1
  have oneFits : 1 < 2^w := by have := al.teamCount; have := al.teamsFit; omega
  rcases Nat.lt_or_ge (row i).kind 1 with h | h
  · exact Or.inl (Fin.ext (kind.trans (by omega : (row i).kind = 0)))
  · apply Or.inr
    apply Fin.ext
    rw [kind, Fin.val_one', Nat.mod_eq_of_lt oneFits]
    omega

/-- Each concrete two-cursor range in the physical scheduler output satisfies the
pair demand and word-space bounds used by every bit of the transmission scan. -/
theorem ScheduledRange.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (f : BroadcastFrame) (teams : f.teams = l.teams) {i : ℕ} (hi : i < l.count) :
    ScheduledRange f (tableWidth l row teams) (tableRange l m i) := by
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  let r := tableRange l m i
  obtain ⟨_,ha,hb,hw,ho⟩ := tableRange_fields image al initial hi
  have first : r.teamA.val < l.teams := ha ▸ (rowsFit.labels i hi).2.1
  have second : r.teamB.val < l.teams := hb ▸ (rowsFit.labels i hi).2.2
  let u : Fin l.teams := ⟨r.teamA.val,first⟩
  let v : Fin l.teams := ⟨r.teamB.val,second⟩
  have ne (h : r.teamA ≠ r.teamB) : (row i).first ≠ (row i).second :=
    fun e => h (Fin.ext (ha.trans (e.trans hb.symm)))
  have bound (h : r.teamA ≠ r.teamB) : r.ordinal.val + r.width.val ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
    rw [show r.ordinal.val = _ from ho, show r.width.val = _ from hw]
    exact l.ordinal_add_width_le row hi (ne h)
  refine ⟨first,second,?_,fun h => (bound h).trans
    ((l.pairWidth_le_sum row le_rfl _).trans rowsFit.widths.le)⟩
  intro h
  have huv : u ≠ v := fun e => h (Fin.ext (show u.val = v.val from congrArg Fin.val e))
  change _ ≤ Routing.demand (l.widthMatrix row) u v
  rw [Routing.demand, ite_eq_right huv]
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  simpa only [TableLayout.widthMatrix, TableLayout.pairKey, mono.map_min, mono.map_max,
    show u.val = (row i).first from ha, show v.val = (row i).second from hb] using bound h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAcross
section
/-! # Cross-team consistency of native endpoint reads

The sender, relay and recipient may have different scratch states. The processor input
images share the same exterior variables, and the built scheduling tables assign both
ends of each physical block the same position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}

/-- The actual routing frame for one team in the common physical wiring. -/
def Wiring.transferFrame (G : Wiring R r t d link inner n Edge) (team : Fin (R+1))
    (header dst : ℕ) : BroadcastFrame :=
  ⟨team, R+1, r, G.program.length+t, link, header, dst⟩

/-- A team memory at a read of a transmission or relay bit. Only the processor input,
the routing tables, and the fields naming these allocations need to survive. -/
structure TransferBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (w header : ℕ) (team : Fin (R+1)) where
  /-- Native public arguments. -/
  pub : Arg → Word w
  /-- The team's current native memory. -/
  mem : Memory w
  /-- Scratch base for the substituted row pin. -/
  ibase : ℕ
  /-- Scratch base for the original pin. -/
  hbase : ℕ
  /-- Advice pin base. -/
  starbase : ℕ
  /-- Scratch destination of the common prefix. -/
  dst : ℕ
  /-- The inputs at their actual processor addresses. -/
  physical : (G.processorFields team pin ext ibase hbase starbase).ContainsInput mem
  /-- The populated schedule and its capacity in the allocated physical link. -/
  schedule : Schedule (G.transferFrame team header dst) width pub mem

private theorem hop_relay {N : ℕ} {h : 2 < N} {a : Fin N → Fin N → ℕ} {u v : Fin N}
    (p : Routing.Hop h a u v) :
    ∃ hd : u ≠ p.1, Routing.relay h hd p.2.val = v := by
  have hp := p.2.property
  by_cases hd : u ≠ p.1
  · simp only [Routing.pairBits, dite_eq_left hd] at hp
    exact ⟨hd, (Finset.mem_filter.mp hp).2⟩
  · simp only [Routing.pairBits, dite_eq_right hd, Finset.notMem_empty] at hp

/-- Reading the scheduled position at the logical endpoint and at the intermediate
team yields the same word of the shared physical exterior assignment. -/
theorem TransferBank.leg_read_swap {u v : Fin (R+1)}
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header v)
    {h : 2 < R+1} (bit : Routing.Hop h width u v) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val / (R+1-2))) := by
  obtain ⟨hd, eq⟩ := hop_relay bit
  have hvu : v ≠ u := eq ▸ (Routing.relay_ne_endpoints h hd bit.2.val).1
  have hval : v.val ≠ u.val := fun e => hvu (Fin.ext e)
  let pos := (Routing.legEquiv h width u v bit).val + header +
    (if v < u then Routing.legLoad h width v u else 0)
  have hc := A.schedule.capacity v hval
  change header + Routing.legLoad h width u v + Routing.legLoad h width v u ≤ link*r at hc
  have hp : pos < r*link := by
    have hl := (Routing.legEquiv h width u v bit).isLt
    dsimp only [pos]
    rw [Nat.mul_comm r link]
    split <;> omega
  obtain ⟨a0, a1, _, a3, a4, a5, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _, b3, b4, b5, _⟩ := B.schedule.frame
  have pa : legPosition (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (A.schedule.table.legPosition_eq bit).trans (by rw [a5]; rfl)
  have pb : legPosition (readings B.pub) (readings B.mem) u v bit.1 (bit.2.val/(R+1-2)) = pos :=
    (B.schedule.table.legPosition_eq bit).trans (by rw [b5]; rfl)
  simp only [routedAddress, a0, a1, a3, a4, b0, b1, b3, b4, pa, pb,
    Wiring.transferFrame, ite_true, ite_eq_right hval]
  exact G.read_exterior_swap u v hvu.symm pin ext A.ibase A.hbase A.starbase
    B.ibase B.hbase B.starbase A.mem B.mem A.physical B.physical ⟨pos,hp⟩

/-- A relay that passes its equality test transmits the same word to the two
logical endpoints at their separately computed local addresses. -/
theorem TransferBank.hop_read_eq {u v : Fin (R+1)} {h : 2 < R+1} (bit : Routing.Hop h width u v)
    (A : TransferBank G pin ext width w header u) (V : TransferBank G pin ext width w header v)
    (B : TransferBank G pin ext width w header bit.1)
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u v bit.1 (bit.2.val / (R+1-2))) :
    A.mem (routedAddress (readings A.pub) (readings A.mem) u v bit.1 (bit.2.val / (R+1-2))) =
      B.mem (routedAddress (readings B.pub) (readings B.mem) bit.1 v u (bit.2.val / (R+1-2))) :=
  (A.leg_read_swap V bit).trans <| (Fin.ext checked.1).trans
    (B.leg_read_swap V (Routing.otherHop h width bit)).symm

/-- The word read by the actual endpoint register program on a descriptor bit. -/
theorem TransferBank.endpoint_eq {u z : Fin (R+1)} (hd : u ≠ z)
    (A : TransferBank G pin ext width w header u) (B : TransferBank G pin ext width w header z)
    {h : 2 < R+1} {j : ℕ} (bound : j < Routing.demand width u z)
    (V : TransferBank G pin ext width w header (Routing.relay h hd j))
    (checked : RelayWordAgrees (readings V.pub) (readings V.mem) u (Routing.relay h hd j) z (j / (R+1-2)))
    (pA pB : Reg) (sA sB : Bank w) (ha : (sA pA).val = z.val) (hb : (sB pB).val = u.val)
    (oa : (sA 15).val + (sA 16).val = j) (ob : (sB 15).val + (sB 16).val = j) :
    A.mem (endpointNat pA A.pub sA A.mem) = B.mem (endpointNat pB B.pub sB B.mem) := by
  let bit : Routing.Hop h width u (Routing.relay h hd j) :=
    ⟨z, ⟨j, by simp [Routing.pairBits, hd, bound]⟩⟩
  have eq := TransferBank.hop_read_eq bit A V B checked
  obtain ⟨a0, a1, _⟩ := A.schedule.frame
  obtain ⟨b0, b1, _⟩ := B.schedule.frame
  simp only [endpointNat_eq, a0, a1, b0, b1, Wiring.transferFrame, ha, hb, oa, ob,
    endpointRelay_eq h hd, endpointRelay_eq h hd.symm, ← Routing.relay_swap h hd j]
  exact eq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableInverse
section
/-! # Recovering the permitted bit assignment from a returning transmission program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Every returning physical traversal determines a permitted assignment to its
locally shared wires. Arithmetic safety and the directory contents are input conditions;
the comparison with each remote sender's source word follows from the return. -/
theorem table_sound (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i))
    {es t mt} (run : Runs pub macros transmitRanges s m es t mt) :
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      mt = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      es.flatMap TeamRAM.Event.choices = tableChoiceBits rows (directoryFrame pub m 0) bits
        (directoryFrame pub m 13).val := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m
  let choices := tableChoiceBits rows self
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ count.val, ∃ bits : ℕ → ℕ → Bool, AtRow self base count ord i t ∧
      mt = M bits i ∧ bs = choices bits i ∧ ∀ j < i, (rows j).allowed self pub (M bits j) (bits j)
  have next {bs a ma fs b mb} (h : Inv bs a ma) (guard : a 5 < a 4)
      (r : Runs pub macros step a ma fs b mb) : Inv (bs ++ fs.flatMap TeamRAM.Event.choices) b mb := by
    obtain ⟨i, _, bits, frame, rfl, rfl, before⟩ := h
    have hi : i < count.val := by
      change (a 5).val < (a 4).val at guard
      rwa [frame.index, frame.bound] at guard
    obtain ⟨rowBits, ok, hm, hb, frame', _⟩ := directory_step_sound frame hi (table bits i hi) (safe bits i hi) r
    let bits' := Function.update bits i rowBits
    have previous {j : ℕ} (hj : j ≤ i) : M bits' j = M bits j :=
      tableMemory_congr rows self pub m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
    have stream : choices bits' i = choices bits i :=
      tableChoiceBits_congr rows self (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) ..)
    have current : bits' i = rowBits := Function.update_self ..
    refine ⟨i+1, hi, bits', frame', ?_, ?_, ?_⟩
    · change mb = (rows i).apply self pub (M bits' i) (bits' i)
      rw [previous le_rfl, current, hm]
    · change choices bits i ++ fs.flatMap TeamRAM.Event.choices =
        choices bits' i ++ (rows i).choiceBits self (bits' i)
      rw [stream, current, hb]
    · intro j hj
      rw [previous (by omega)]
      by_cases he : j = i
      · subst j; rwa [current]
      · rw [show bits' j = bits j from Function.update_of_ne he ..]
        exact before j (by omega)
  change Runs _ _ (.seq setup (.whileLt 5 4 step)) _ _ _ _ _ at run
  cases run with
  | atom ha => cases ha
  | @seq _ _ _ _ fs a ma gs _ _ rs loop =>
    obtain ⟨es,u,rs',_,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
    obtain ⟨_,ha,hm⟩ := rs'.unique_of_deterministic (by decide) rs
    subst a; subst ma
    have frame : AtRow self base count ord 0 u :=
      ⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩
    have init : Inv [] u m := ⟨0, Nat.zero_le _, fun _ _ => false, frame, rfl, rfl, by simp⟩
    obtain ⟨⟨i, hle, bits, frame', hmt, hstream, permitted⟩, hexit⟩ :=
      loop.while_choices_invariant 5 4 step Inv next rfl [] init
    have heq : i = count.val := by
      change ¬(t 5).val < (t 4).val at hexit
      rw [frame'.index, frame'.bound] at hexit
      omega
    subst i
    refine ⟨bits, permitted, hmt, ?_⟩
    rw [List.flatMap_append, Pins.noChoices rs (by decide)]
    exact hstream

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionProgramBits
section
/-! # A physical transmission run with its exact chronological choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The transmission program realizes each allowed row assignment. Its only binary
choices are the local shared-wire bits, in row and slot order. The cost charges payload
work to the executing team. -/
theorem table_runs_bits (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      es.flatMap TeamRAM.Event.choices =
        tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let team := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows team pub m bits
  let B := tableChoiceBits rows team bits
  let cost (i : ℕ) := 20 + decision.depth + (rows i).teamCost team
  have loop (k i : ℕ) (remains : i+k=count.val) (u : Bank w) (hu : AtRow team base count ord i u) :
      ∃ es t, Runs pub macros (.whileLt 5 4 step) u (M i) es t (M count.val) ∧
        B i ++ es.flatMap TeamRAM.Event.choices = B count.val ∧
        traceCost es ≤ (∑ j ∈ Finset.Ico i count.val, cost j) + 1 := by
    induction k generalizing i u with
    | zero =>
      have h : i = count.val := by omega
      subst i
      have guard : ¬u 5 < u 4 := by
        change ¬(u 5).val < (u 4).val
        simp only [hu.index, hu.bound, lt_self_iff_false, not_false_eq_true]
      exact ⟨_,u,Runs.whileDone guard,by simp [tick],by simp; exact le_rfl⟩
    | succ k ih =>
      have hi : i < count.val := by omega
      have guard : u 5 < u 4 := by
        change (u 5).val < (u 4).val
        simpa only [hu.index, hu.bound] using hi
      obtain ⟨es,t,r,hb,ht,hc⟩ := directory_step_bits (macros := macros) hu hi
        (table i hi) (bits i) (allowed i hi)
      obtain ⟨fs,v,rr,hb',hc'⟩ := ih (i+1) (by omega) t ht
      refine ⟨_,v,Runs.whileStep guard r rr,?_,?_⟩
      · simp only [tick,List.flatMap_cons,List.nil_append,List.flatMap_append,hb]
        simpa only [B,tableChoiceBits,List.append_assoc] using hb'
      · change 1 + traceCost (es ++ fs) ≤ _
        rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hi]
        dsimp only [cost] at *
        omega
  obtain ⟨es,u,setupRun,hs,hteam,h1,h0,h5,hbase,hcount,hord⟩ := setup_runs pub macros s m
  have start : AtRow team base count ord 0 u :=
    ⟨hteam,h1,h0,by simpa [cursorAt,base] using hbase,hcount,by simp [h5],by simpa [cursorAt,ord] using hord⟩
  obtain ⟨fs,t,r,hb,hc⟩ := loop count.val 0 (Nat.zero_add _) u start
  refine ⟨_,t,setupRun.seq r,?_,?_⟩
  · rw [List.flatMap_append, Pins.noChoices setupRun (by decide), List.nil_append]
    exact hb
  · rw [cost_append]
    rw [Nat.Ico_zero_eq_range] at hc
    simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hc
    exact (Nat.add_le_add hs hc).trans_eq (by dsimp [team,count]; ring)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceDecoder
section
/-! # Decoding finite words into locally shared transmission bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Number of actual private choices made by rows strictly before row `k`. -/
def choiceOffset (rows : ℕ → Range w) (self : Word w) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0

/-- Read row `i`, slot `j` from the chronological stream at its absolute bit offset.
Out-of-range accesses have a fixed default and never contribute to the encoded stream
when its length matches the directory. -/
def decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (i j : ℕ) : Bool :=
  (bs[choiceOffset rows self i + j]?).getD false

private theorem decode_prefix (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (k : ℕ) :
    tableChoiceBits rows self (decodeChoices rows self bs) k =
      List.ofFn (fun i : Fin (choiceOffset rows self k) => (bs[i.val]?).getD false) := by
  induction k with
  | zero => simp [tableChoiceBits, choiceOffset]
  | succ k ih =>
    rw [tableChoiceBits, ih]
    have next : choiceOffset rows self (k+1) = choiceOffset rows self k +
        if (rows k).selected self = some (some .sharedHere) then (rows k).width.val else 0 :=
      Finset.sum_range_succ ..
    by_cases h : (rows k).selected self = some (some .sharedHere)
    · simp only [Range.choiceBits,h,ite_true] at next ⊢
      rw [next,List.ofFn_add]
      rfl
    · simp only [h,ite_false,Nat.add_zero] at next
      simp only [Range.choiceBits,h,ite_false,List.append_nil,next,Fin.val_cast]

/-- Every bit string of the physical directory's exact length round-trips through the
canonical offset decoder. This gives one representative assignment per finite word. -/
theorem tableChoiceBits_decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool)
    {k : ℕ} (h : bs.length = choiceOffset rows self k) :
    tableChoiceBits rows self (decodeChoices rows self bs) k = bs := by
  rw [decode_prefix, ← h]
  calc
    _ = List.ofFn (fun i : Fin bs.length => bs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      rw [List.getElem?_eq_getElem i.isLt]
      rfl
    _ = bs := List.ofFn_getElem

/-- Replacing a raw assignment by the canonical decoding of its chronological stream
preserves each row's address and data checks at the actual intermediate memory. -/
theorem decodeChoices_allowed (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (a : ℕ → ℕ → Bool) (k i : ℕ) (hi : i < k) :
    let decoded := decodeChoices rows self (tableChoiceBits rows self a k)
    (rows i).allowed self pub (tableMemory rows self pub m decoded i) (decoded i) ↔
      (rows i).allowed self pub (tableMemory rows self pub m a i) (a i) := by
  dsimp only
  have round := tableChoiceBits_decodeChoices rows self _ (tableChoiceBits_length rows self a k)
  rw [tableMemory_eq_of_choices rows self pub m round i hi.le]
  exact (rows i).allowed_congr_choices self pub _ ((tableChoiceBits_eq_iff rows self _ a k).mp round i hi)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
