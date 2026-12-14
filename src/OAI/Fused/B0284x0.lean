-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0269x1

-- SOURCE OAI.Computability.BorderVNP.TransmissionSafeAllocation
section
/-! # Read-only schedule allocation and the exact sender acceptance condition -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Exclusive upper bound on the routing frame, cubic offsets and oriented totals. -/
def scheduleCeiling (pub : Arg → ℕ) (mem : ℕ → ℕ) (R : ℕ) : ℕ :=
  max (pub 0+26) (max (frameField pub mem 17+R^3) (frameField pub mem 18+R^2))

private theorem two_digits_lt {a b R : ℕ} (ha : a < R) (hb : b < R) : a*R+b < R^2 :=
  calc a*R+b < a*R+R := Nat.add_lt_add_left hb _
       _ = (a+1)*R := (Nat.succ_mul ..).symm
       _ ≤ R^2 := by simpa only [pow_two] using Nat.mul_le_mul_right R ha

/-- All actually addressed schedule words lie below the aggregate allocation bound. -/
theorem scheduleRead_lt_ceiling {pub : Arg → ℕ} {mem : ℕ → ℕ} {R a : ℕ}
    (hr : scheduleRead pub mem R a) : a < scheduleCeiling pub mem R := by
  rcases hr with ⟨i,hi,rfl⟩ | ⟨u,v,j,rfl⟩ | ⟨u,v,rfl⟩
  · unfold scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    have span : (u.val*R+v.val)*R+j.val < R^3 :=
      calc (u.val*R+v.val)*R+j.val < (u.val*R+v.val)*R+R := Nat.add_lt_add_left j.isLt _
           _ = (u.val*R+v.val+1)*R := (Nat.succ_mul ..).symm
           _ ≤ R^3 := by simpa only [pow_succ R 2] using Nat.mul_le_mul_right R uv
    unfold tripleIndex scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    unfold pairIndex scheduleCeiling
    omega

/-- Placing the written cell-input ranges after the routing tables establishes
disjointness for every intermediate lookup without any hypothesis about its execution. -/
theorem Range.scheduleSeparated_of_above (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ)
    (bounds : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      scheduleCeiling (readings pub) (readings m) teams ≤ (r.bank self d).val ∧
        (r.bank self d).val+r.width.val ≤ 2^w) : r.scheduleSeparated self pub m teams := by
  intro mode sel d hd
  obtain ⟨lo, fit⟩ := bounds mode sel d hd
  exact ⟨fit, fun _ h => Or.inl ((scheduleRead_lt_ceiling h).trans_le lo)⟩

/-- Any accepted row forces the explicit physical sender checks, bit for bit. -/
theorem Range.senderMatches_of_allowed {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} (ok : r.allowed self pub m bits)
    (fit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w) :
    r.senderMatches self pub m := by
  intro hs j hj
  obtain ⟨role, sel, permits⟩ := ok
  have hr : role = some .sendData := Option.some.inj (sel.symm.trans hs)
  let t := Function.update (r.bank self) (16 : Reg) (Fin.ofNat _ j)
  have row : rangeBank t = r := by cases r; rfl
  have permit := permits .sendData hr j hj t row rfl rfl rfl (Function.update_self ..)
  rw [rangeMemory_send] at permit
  have matchBit := permit.2
  have ht : (t 16).val = j := by rw [show t 16 = Fin.ofNat _ j from Function.update_self ..,
    Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  have h12 : (t 12).val = r.source.val := rfl
  have h10 : (t 10).val = r.teamB.val := rfl
  have h15 : (t 15).val = r.ordinal.val := rfl
  rw [Fin.val_add, h12, ht, Nat.mod_eq_of_lt (by have := fit hs; omega), endpointNat_eq] at matchBit
  simpa only [Range.senderAddress, h10, h15, ht] using matchBit

/-- Under the checked schedule and numeric allocations, the sole remaining acceptance
condition is comparison with the prescribed source bits on a transmitting team. -/
theorem Range.allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (bits : ℕ → Bool) : r.allowed self pub m bits ↔ r.senderMatches self pub m :=
  ⟨fun h => Range.senderMatches_of_allowed h sourceFit, fun h =>
    r.allowed_of_tables a span self hs kind sep sourceFit h bits⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableSafety
section
/-! # Endpoint address safety throughout the actual sequence of memory updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The routing read addresses themselves remain fixed if the frame fields are preserved. -/
theorem KeepsSchedule.sameReads {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (a : ℕ) : scheduleRead pub m' R a ↔ scheduleRead pub m R a := by
  simp only [scheduleRead, keep.field (by decide : 17 ≤ 25), keep.field (by decide : 18 ≤ 25)]

/-- Immutability of the concrete schedule composes across successive ranges. -/
theorem KeepsSchedule.trans {pub : Arg → ℕ} {R : ℕ} {m m' m'' : ℕ → ℕ}
    (k : KeepsSchedule pub R m m') (k' : KeepsSchedule pub R m' m'') : KeepsSchedule pub R m m'' :=
  fun a ha => (k' a ((k.sameReads a).mpr ha)).trans (k a ha)

/-- The destination-separation certificate established at the beginning of the directory
still applies at any later memory with the same routing table. -/
theorem Range.scheduleSeparated_of_keeps {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m m' : Memory w} {R : ℕ} (keep : KeepsSchedule (readings pub) R (readings m) (readings m'))
    (sep : r.scheduleSeparated self pub m R) : r.scheduleSeparated self pub m' R := by
  intro mode sel d hd
  obtain ⟨fit, away⟩ := sep mode sel d hd
  exact ⟨fit, fun a ha => away a ((keep.sameReads a).mp ha)⟩

private theorem keeps_after_range {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {R : ℕ} (sep : r.scheduleSeparated self pub m R) (bits : ℕ → Bool) :
    KeepsSchedule (readings pub) R (readings m) (readings (r.apply self pub m bits)) := by
  cases sel : r.selected self with
  | none => simp only [Range.apply, sel]; exact fun _ _ => rfl
  | some role =>
    cases role with
    | none => simp only [Range.apply, sel, finishedMemory]; exact fun _ _ => rfl
    | some mode =>
      change KeepsSchedule _ R _ (readings ((r.selected self).elim m (fun role =>
        finishedMemory role pub (r.bank self) m bits)))
      rw [sel]
      exact rangeMemory_keepsSchedule mode pub (r.bank self) m bits r.width.val le_rfl
        (fun d hd => (sep mode sel d hd).1) (fun a ha d hd => (sep mode sel d hd).2 a ha)

/-- The actual frame, offsets, and oriented load entries survive all earlier ranges,
including ranges that overwrite destinations many times. Only the written intervals
of a team that actually handles a range are required to avoid those arrays. -/
theorem tableMemory_keepsSchedule (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (R k : ℕ)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m R) :
    KeepsSchedule (readings pub) R (readings m) (readings (tableMemory rows self pub m bits k)) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have prev := ih (fun i hi => sep i (by omega))
    exact prev.trans (keeps_after_range (Range.scheduleSeparated_of_keeps prev (sep k (by omega))) _)

/-- A numerical certificate for the entire sparse directory. Each row's addresses are
checked in the actual prefix memory. The schedule bounds need to be established just
once, before the first destination write. -/
theorem allTableArithmetic {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams) :
    ∀ bits : ℕ → ℕ → Bool, ∀ i < count,
      (rows i).arithmeticSafe self pub (tableMemory rows self pub m bits i) := by
  intro bits i hi
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i
    (fun j hj => sep j (hj.trans hi))
  exact Range.arithmeticSafe_of_tables (a.of_keeps keep) (spans i hi) self hs
    (Range.scheduleSeparated_of_keeps keep (sep i hi))

/-- In the actual memory at the beginning of any directory row, the predicate consumed
by the native forward proof equals just its physical sender comparison. -/
theorem table_allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (kind : ∀ i < count, (rows i).kind = 0 ∨ (rows i).kind = 1)
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams)
    (sourceFit : ∀ i < count, (rows i).selected self = some (some .sendData) →
      (rows i).source.val+(rows i).width.val ≤ 2^w) (bits : ℕ → ℕ → Bool) {i : ℕ} (hi : i<count) :
    (rows i).allowed self pub (tableMemory rows self pub m bits i) (bits i) ↔
      (rows i).senderMatches self pub (tableMemory rows self pub m bits i) := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i (fun j hj => sep j (hj.trans hi))
  exact Range.allowed_iff_senderMatches (a.of_keeps keep) (spans i hi) self hs (kind i hi)
    (Range.scheduleSeparated_of_keeps keep (sep i hi)) (sourceFit i hi) (bits i)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSenderStable
section
/-!
# Sender acceptance is independent of preceding local choices

The sender reads an origin and an exterior input selected by an immutable routing table.
Only destination slots are writable during the sparse directory scan. Protecting those two
input regions fixes the acceptance of a sender row before any locally shared bits are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open private selected_remote remote peerWord from OAI.Fused.B0269x0

variable {w : ℕ}

/-- For a data sender, the local team is the first endpoint and the second endpoint differs. -/
theorem Range.sender_endpoints {r : Range w} {self : Word w}
    (sel : r.selected self = some (some .sendData)) : self = r.teamA ∧ r.teamA ≠ r.teamB := by
  obtain ⟨hne, ha | hb⟩ := selected_remote sel (by trivial)
  · exact ⟨ha.1,hne⟩
  · exact (hne (show r.teamB = r.teamA from hb.2).symm).elim

/-- An immutable schedule gives the same physical address for an arbitrary fitted relay leg. -/
theorem KeepsSchedule.routedAddress {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (teams : frameField pub m 1 = R)
    (u v y : Fin R) (q : ℕ) :
    routedAddress pub m' u v y q = routedAddress pub m u v y q := by
  have hfront : m' (tripleIndex (frameField pub m 17) R u v y) = m _ :=
    keep _ (.inr (.inl ⟨u,v,y,rfl⟩))
  have htotal : m' (pairIndex (frameField pub m 18) R v u) = m _ :=
    keep _ (.inr (.inr ⟨v,u,rfl⟩))
  simp only [BorderVNP.RoutingISA.routedAddress, legPosition, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), keep.field (by decide : 3 ≤ 25), keep.field (by decide : 4 ≤ 25),
    keep.field (by decide : 5 ≤ 25), keep.field (by decide : 17 ≤ 25),
    keep.field (by decide : 18 ≤ 25), teams, hfront, htotal]

/-- Any earlier writes outside the routing schedule leave the actual endpoint selected for
a sender at the same address, including the ordinal division and the cyclic relay choice. -/
theorem Range.senderAddress_of_keeps {r : Range w} {pub : Arg → Word w} {m m' : Memory w}
    {f : BroadcastFrame} (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m'))
    (self : Word w) (hs : self.val = f.team) (sel : r.selected self = some (some .sendData))
    (hB : r.teamB.val < f.teams) (j : ℕ) :
    r.senderAddress pub m' j = r.senderAddress pub m j := by
  obtain ⟨rfl, hd⟩ := r.sender_endpoints sel
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  let v : Fin f.teams := ⟨r.teamB.val,hB⟩
  have huv : u ≠ v := fun e => hd (Fin.ext (hs.trans (congrArg Fin.val e)))
  let z := Routing.relay fit.three huv (r.ordinal.val+j)
  have hrelay : endpointRelay f.teams f.team r.teamB.val (r.ordinal.val+j) = z.val :=
    endpointRelay_eq fit.three huv _
  have eq := keep.routedAddress im.2.1 u z v ((r.ordinal.val+j)/(f.teams-2))
  simpa only [Range.senderAddress, keep.field (by decide : 0 ≤ 25),
    keep.field (by decide : 1 ≤ 25), im.1, im.2.1, hrelay] using eq

/-- A protected address lies outside every destination interval actually written for
this descriptor and team. Unused destination fields are immaterial. -/
def Range.protectsCell (r : Range w) (self : Word w) (a : ℕ) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧
      (a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a)

private theorem Range.apply_protected {r : Range w} {self : Word w} {a : ℕ}
    (protect : r.protectsCell self a) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    r.apply self pub m bits a = m a := by
  cases sel : r.selected self with
  | none => simp [Range.apply,sel]
  | some role =>
    cases role with
    | none => simp [Range.apply,sel,finishedMemory]
    | some mode =>
      simp only [Range.apply, sel, Option.elim_some, finishedMemory]
      exact rangeMemory_eq_of_outside mode pub (r.bank self) m bits r.width.val a
        (fun d hd => (protect mode sel d hd).1) (fun d hd => (protect mode sel d hd).2)

/-- A directory prefix preserves a protected source or exterior bit through the true
memory changes of every earlier incident row. -/
theorem tableMemory_protected (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (k a : ℕ)
    (protect : ∀ i < k, (rows i).protectsCell self a) : tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Range.apply_protected (protect k (by omega)) pub _ _).trans (ih fun i hi => protect i (by omega))

/-- The sender constraints in the prefix memory equal the constraints on the original
literal/substitution and physical wire words when their two read addresses are protected. -/
theorem table_senderMatches_stable {f : BroadcastFrame} (rows : ℕ → Range w) (self : Word w)
    (pub : Arg → Word w) (m : Memory w) (bits : ℕ → ℕ → Bool) (k : ℕ)
    (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) (hs : self.val = f.team)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m f.teams)
    (peer : (rows k).teamB.val < f.teams)
    (protect : (rows k).selected self = some (some .sendData) → ∀ j < (rows k).width.val,
      ∀ i < k, (rows i).protectsCell self ((rows k).source.val+j) ∧
        (rows i).protectsCell self ((rows k).senderAddress pub m j)) :
    (rows k).senderMatches self pub (tableMemory rows self pub m bits k) ↔
      (rows k).senderMatches self pub m := by
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams k sep
  apply forall_congr'
  intro sel
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Range.senderAddress_of_keeps im fit keep self hs sel peer j,
    tableMemory_protected rows self pub m bits k ((rows k).source.val+j) (fun i hi => (protect sel j hj i hi).1),
    tableMemory_protected rows self pub m bits k ((rows k).senderAddress pub m j) (fun i hi => (protect sel j hj i hi).2)]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
