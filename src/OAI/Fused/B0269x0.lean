-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0248x0
import OAI.Fused.B0254
import OAI.Fused.B0232
import OAI.Fused.B0248x2
import OAI.Fused.B0238

-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseBit
section
/-! # Inverting the physical transmission bit handlers

Arithmetic address safety alone is assumed. For a sending team, a successful native
return itself establishes equality of the actual source and link words. The only
handler consuming a private bit is the locally shared case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Whether a fragment has neither stores nor private burst writes. -/
def Code.storeFree : Code → Bool
  | .store .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.storeFree && b.storeFree
  | .whileLt _ _ a => a.storeFree
  | _ => true

/-- A store-free returning fragment leaves the entire actual memory unchanged. -/
theorem Runs.memory_eq_of_storeFree {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es t mt} (r : Runs pub macros c s m es t mt) (h : c.storeFree = true) : mt = m := by
  induction r with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom, Code.storeFree] at atomic h <;> try contradiction
    case binary op d i j =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact (jh hr).trans (ih hl)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ih (by split <;> assumption)
  | whileDone => rfl
  | whileStep _ _ _ ih jh => exact (jh h).trans (ih h)

namespace Transmission

variable {w : ℕ}

/-- Address arithmetic hypotheses for a bit handler. A sender's data check is a
separate assertion that is forced by successful native execution. -/
def Role.addressSafe (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData | .receiveA => (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)
  | .receiveB => (endpoint 9).safeReadOnly w (readings pub) (readings m) (readings s)

/-- Choices of one bit interval, empty at every transmitting or receiving endpoint. -/
def Role.bits (mode : Role) (b : Bool) : List Bool := if mode = .sharedHere then [b] else []

/-- A canonical step has precisely the specified choices and physical effects. -/
theorem role_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  by_cases hs : mode = .sharedHere
  · subst mode
    obtain ⟨es,t,r,_,hb,hl⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,by simpa [Role.bits] using hb,hl,r.cost_le_slots (by decide)⟩
  · obtain ⟨es,t,r,hc,hl⟩ := role_runs mode pub macros s m b ok
    have hd : mode.bitCode.deterministic = true := by cases mode <;> first | decide | contradiction
    exact ⟨es,t,r, by simpa [Role.bits, hs] using Pins.noChoices r hd, hl, hc⟩

/-- A successful bit-handler return determines its permittedness, its exact memory
update, and its choice string. Sender agreement is inferred from the physical comparison. -/
theorem role_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : mode.addressSafe pub s m) {es t mt}
    (r : Runs pub macros mode.bitCode s m es t mt) :
    let b := (es.flatMap TeamRAM.Event.choices).headD false
    mode.permits pub s m ∧ mt = mode.output pub s m b ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  let b := (es.flatMap TeamRAM.Event.choices).headD false
  have hp : mode.permits pub s m := by
    cases mode with
    | sendData =>
      have hm := r.memory_eq_of_storeFree (by decide)
      exact ⟨safe, (send_runs_iff pub macros s m safe).mp ⟨es,t, hm ▸ r⟩⟩
    | sharedHere | dataHere | receiveA | receiveB => exact safe
  obtain ⟨fs,u,rr,hbits,hu,hcost⟩ := role_runs_bits mode pub macros s m b hp
  have compat : ∃ tail tail' : List Bool, fs.flatMap TeamRAM.Event.choices ++ tail =
      es.flatMap TeamRAM.Event.choices ++ tail' := by
    rw [hbits, Role.bits]
    by_cases h : mode = .sharedHere
    · simp only [h, ite_true]
      cases he : es.flatMap TeamRAM.Event.choices with
      | nil => exact ⟨[], [b], by simp⟩
      | cons v vs => exact ⟨vs, [], by simp [b, he]⟩
    · exact ⟨es.flatMap TeamRAM.Event.choices, [], by simp [h]⟩
  obtain ⟨u',v',he⟩ := compat
  obtain ⟨etr, eb, em⟩ := DiagonalResidueRAM.unique_returns (by cases mode <;> decide) rr r he
  exact ⟨hp, em.symm, (congrArg (List.flatMap TeamRAM.Event.choices) etr.symm).trans hbits, eb ▸ hu, etr ▸ hcost⟩

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseScan
section
/-! # Recovering the actual local choices and sender checks of a full bit scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A loop invariant carrying the chronological binary choice stream. -/
theorem Runs.while_choices_invariant {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : List Bool → Bank w → Memory w → Prop)
    (step : ∀ {bs s m es t mt}, Inv bs s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt)
    (same : c = .whileLt cursor bound body) (bs : List Bool) (init : Inv bs s m) :
    Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt ∧ ¬t cursor < t bound := by
  induction run generalizing bs with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone hg => cases same; exact ⟨by simpa [tick] using init, hg⟩
  | whileStep hg r _ _ ih =>
    cases same
    simpa [tick, List.append_assoc] using ih rfl _ (step init hg r)

namespace Transmission

open private output_sameRange from OAI.Fused.B0248x0

variable {w : ℕ}

/-- The trace word for the first `k` positions of a role, empty at nonlocal roles. -/
def Role.prefixBits (mode : Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  if mode = .sharedHere then List.ofFn (fun i : Fin k => bits i.val) else []

/-- Choices beyond a prefix do not affect that prefix's actual memory. -/
theorem rangeMemory_congr (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    {a b : ℕ → Bool} {k : ℕ} (h : ∀ i < k, a i = b i) :
    rangeMemory mode pub s m a k = rangeMemory mode pub s m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, h k (by omega), ih (fun i hi => h i (by omega))]

private theorem prefixBits_update (mode : Role) (k : ℕ) (a : ℕ → Bool) (v : Bool) :
    mode.prefixBits k a ++ mode.bits v = mode.prefixBits (k+1) (Function.update a k v) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc, Function.update_self]
    congr 2
    funext i
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) ..).symm
  · simp [Role.prefixBits, Role.bits, h]

private theorem permits_congr (mode : Role) (pub : Arg → Word w) {s t : Bank w} {m : Memory w}
    (h : sameRange s t) (safe : mode.addressSafe pub t m) (ok : mode.permits pub s m) :
    mode.permits pub t m := by
  cases mode with
  | sendData =>
    refine ⟨safe, ?_⟩
    have eq := ok.2
    simpa only [endpointNat_eq, h 10 (by decide), h 12 (by decide), h 15 (by decide), h 16 (by decide)]
      using eq
  | sharedHere | dataHere | receiveA | receiveB => exact safe

/-- All endpoint arithmetic stays in range on each possible guessed prefix. This
assumption does not require any source/link equality. -/
def SafeScan (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  ∀ bits : ℕ → Bool, ∀ j < (s 11).val, ∀ t,
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
    mode.addressSafe pub t (rangeMemory mode pub s m bits j)

/-- Every returning scan has the precise memory and guess effects of a permitted
role assignment. The guard's exit also fixes the final offset exactly. -/
theorem scan_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0) (safe : SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros (scan mode.bitCode) s m es t mt) :
    ∃ bits : ℕ → Bool, es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      mt = rangeMemory mode pub s m bits (s 11).val ∧ sameRange (Function.update s 16 (s 11)) t ∧
      Ready (some mode) pub s m bits := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let mem (bits : ℕ → Bool) (i : ℕ) := rangeMemory mode pub s m bits i
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ N, ∃ bits : ℕ → Bool, bs = mode.prefixBits i bits ∧
      sameRange (bank i) t ∧ mt = mem bits i ∧
      ∀ j < i, ∀ v, sameRange (bank j) v → mode.permits pub v (mem bits j)
  have cursor {i : ℕ} {v : Bank w} (hi : i ≤ N) (hv : sameRange (bank i) v) :
      (v 16).val = i ∧ (v 11).val = N := by
    have hfit := hi.trans_lt (s 11).isLt
    simp only [hv 16 (by decide), hv 11 (by decide), bank, N, Function.update_self,
      Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt hfit, and_self]
  have step {bs v mv fs z mz} (init : Inv bs v mv) (guard : v 16 < v 11)
      (hr : Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) v mv fs z mz) :
      Inv (bs ++ fs.flatMap TeamRAM.Event.choices) z mz := by
    obtain ⟨i, hi, bits, rfl, hv, rfl, hprev⟩ := init
    have hlt : i < N := by
      change (v 16).val < (v 11).val at guard
      simpa [(cursor hi hv).1,(cursor hi hv).2] using guard
    cases hr with
    | atom ha => cases ha
    | @seq _ _ _ _ gs u mu hs _ _ rbit rinc =>
      let b := (gs.flatMap TeamRAM.Event.choices).headD false
      let bits' := Function.update bits i b
      obtain ⟨hperm, hmem, hbits, hu, _⟩ := role_sound mode pub macros v _ (safe bits i hlt v hv) rbit
      change gs.flatMap TeamRAM.Event.choices = mode.bits b at hbits
      have inc : Runs pub macros (.binary .add 16 16 1) u mu [tick w]
          (Function.update u 16 (u 16 + u 1)) mu := Runs.localStep _ rfl rfl
      obtain ⟨einc, ebank, emem⟩ := inc.unique_of_deterministic (by decide) rinc
      subst hs; subst z; subst mz
      have earlier {j : ℕ} (hj : j ≤ i) : mem bits' j = mem bits j :=
        rangeMemory_congr mode pub s m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
      refine ⟨i+1, hlt, bits', ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, tick, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hbits]
        exact prefixBits_update mode i bits b
      · intro j hj
        by_cases he : j = 16
        · subst j
          simp only [Function.update_self, hu 16 (by decide), hu 1 (by decide), hv 1 (by decide),
            hv 16 (by decide), bank, Function.update_self, Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [bank, Function.update_of_ne he, hu j hj, hv j hj]
      · change mu = mode.output pub (bank i) (mem bits' i) (bits' i)
        rw [earlier le_rfl, show bits' i = b from Function.update_self .., hmem]
        exact output_sameRange _ _ _ _ hv
      · intro j hj v' hv'
        have hji : j ≤ i := by omega
        rw [earlier hji]
        by_cases hji' : j = i
        · subst j
          apply permits_congr mode pub (fun k hk => (hv' k hk).trans (hv k hk).symm)
            (safe bits i hlt v' hv') hperm
        · exact hprev j (by omega) v' hv'
  have init : Inv [] s m := by
    refine ⟨0, Nat.zero_le _, fun _ => false, ?_, ?_, rfl, by simp⟩
    · simp [Role.prefixBits]
    · intro j _
      by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨⟨i,hi,bits,hbits,ht,rfl,perm⟩,exit⟩ :=
    r.while_choices_invariant 16 11 _ Inv step rfl [] init
  have hit : i = N := by
    change ¬(t 16).val < (t 11).val at exit
    rw [(cursor hi ht).1, (cursor hi ht).2] at exit
    omega
  subst i
  refine ⟨bits, by simpa using hbits, rfl, ?_, ?_⟩
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht
  · intro other he
    cases he
    exact perm

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChoiceScan
section
/-! # Prescribed chronological choices in a returning native transmission scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open private output_sameRange from OAI.Fused.B0248x0

variable {w : ℕ}

/-- One more bit appends precisely its possible private choice to the role's stream. -/
theorem Role.prefixBits_succ (mode : Role) (k : ℕ) (bits : ℕ → Bool) :
    mode.prefixBits (k+1) bits = mode.prefixBits k bits ++ mode.bits (bits k) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc]
  · simp [Role.prefixBits, Role.bits, h]

/-- For each permitted assignment, there is an actual returning scan with precisely
the assigned chronological choices, final memory, and endpoint cursor. -/
theorem scan_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready (some mode) pub s m bits) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t (rangeMemory mode pub s m bits (s 11).val) ∧
      es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val*(mode.bitCode.slots+2)+1 := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let M := rangeMemory mode pub s m bits
  have go (k i : ℕ) (hi : i+k=N) (v : Bank w) (hv : sameRange (bank i) v) :
      ∃ es t, Runs pub macros (scan mode.bitCode) v (M i) es t (M N) ∧
        mode.prefixBits i bits ++ es.flatMap TeamRAM.Event.choices = mode.prefixBits N bits ∧
        sameRange (bank N) t ∧ traceCost es ≤ k*(mode.bitCode.slots+2)+1 := by
    induction k generalizing i v with
    | zero =>
      have e : i = N := by omega
      subst i
      have guard : ¬v 16 < v 11 := by
        change ¬(v 16).val < (v 11).val
        simp [hv 16 (by decide), hv 11 (by decide), bank, N]
      exact ⟨_,v,.whileDone guard,by simp [tick],hv,by simp only [Nat.zero_mul, Nat.zero_add]; exact le_rfl⟩
    | succ k ih =>
      have hlt : i<N := by omega
      have guard : v 16 < v 11 := by
        change (v 16).val < (v 11).val
        simpa only [hv 16 (by decide), hv 11 (by decide), bank, Function.update_self,
          Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat,
          Nat.mod_eq_of_lt (hlt.trans (s 11).isLt)] using hlt
      obtain ⟨es,u,r,bs,hu,ct⟩ := role_runs_bits mode pub macros v (M i) (bits i)
        (ok mode rfl i hlt v hv)
      let z := Function.update u 16 (u 16 + u 1)
      have hm : mode.output pub v (M i) (bits i) = M (i+1) := output_sameRange _ _ _ _ hv
      rw [hm] at r
      have inc : Runs pub macros (.binary .add 16 16 1) u (M (i+1)) [tick w] z (M (i+1)) :=
        Runs.localStep _ rfl rfl
      have hz : sameRange (bank (i+1)) z := by
        intro j hj
        by_cases he : j=16
        · subst j
          simp only [z, bank, Function.update_self, hu 16 (by decide), hu 1 (by decide),
            hv 16 (by decide), hv 1 (by decide), Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [z, bank, Function.update_of_ne he, hu j hj, hv j hj]
      obtain ⟨fs,t,rr,bf,ht,cf⟩ := ih (i+1) (by omega) z hz
      refine ⟨_, t, Runs.whileStep guard (r.seq inc) rr, ?_, ht, ?_⟩
      · simpa only [tick, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
          List.append_nil, bs, Role.prefixBits_succ, List.append_assoc] using bf
      · change 1+traceCost ((es++[tick w])++fs) ≤ _
        rw [cost_append, cost_append, Nat.succ_mul]
        change 1+(traceCost es+1+traceCost fs) ≤ _
        omega
  have init : sameRange (bank 0) s := fun j _ => by by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨es,t,rr,bs,ht,ct⟩ := go N 0 (by omega) s init
  refine ⟨es,t,rr, ?_, ?_,ct⟩
  · have e : mode.prefixBits 0 bits = [] := by simp [Role.prefixBits]
    simpa only [e, List.nil_append] using bs
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInverseDispatch
section
/-! # Exact effects and chronological choices of a sparse transmission dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- A skipped payload emits no guesses. An active payload emits its role's choice word. -/
def optionBits (role : Option Role) (k : ℕ) (bits : ℕ → Bool) : List Bool :=
  role.elim [] fun mode => mode.prefixBits k bits

/-- Exact choices in the forward dispatch of a permitted role. -/
theorem Decision.run_bits {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip => cases hrole; exact ⟨_,_,Runs.localStep _ rfl rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hb,hl,hc⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    exact ⟨es,t,r,hb,fun i hi => (hl i hi.le).trans
      (Function.update_of_ne (fun he => by subst i; omega) ..),by simpa [Decision.depth,payloadCost] using hc⟩
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · obtain ⟨es,t,r,bs,hl,hc⟩ := iha (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · obtain ⟨es,t,r,bs,hl,hc⟩ := ihb (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

/-- Every returning dispatch selected a valid role. Its chronological choice word gives
the local assignment, and each source comparison in its actual scan succeeded. -/
theorem Decision.sound (D : Decision) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (safe : ∀ mode, D.role s = some (some mode) → SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros D.code s m es t mt) :
    ∃ role : Option Role, ∃ bits : ℕ → Bool, D.role s = some role ∧
      Ready role pub s m bits ∧ mt = finishedMemory role pub s m bits ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D generalizing es t mt with
  | invalid => cases r with | atom ha => cases ha
  | skip =>
    have canon : Runs pub macros .nop s m [tick w] s m := Runs.localStep _ rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := canon.unique_of_deterministic (by decide) r
    exact ⟨none,fun _ => false,rfl,(fun _ h => by cases h),rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    obtain ⟨bits,hb,hm,hl,ok⟩ := scan_sound mode pub macros s m h1 h0 (safe mode rfl) r
    obtain ⟨fs,u,forward,fb,_,ct⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    have hb' : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [hb,fb]
    have tag : ∀ i, (scan mode.bitCode).program.tag i = .native := by cases mode <;> decide
    have eq := (DiagonalResidueRAM.unique_returns tag forward r hb').1
    refine ⟨some mode,bits,rfl,ok,hm,hb,fun i hi => ?_,by simpa [Decision.depth,payloadCost,← eq] using ct⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    change Runs _ _ (.ifEq x y a.code b.code) _ _ _ _ _ at r
    cases r with
    | atom ha => cases ha
    | @ifEq _ _ _ _ _ _ fs _ _ hr =>
      by_cases he : s x = s y
      · rw [ite_eq_left he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := iha
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega
      · rw [ite_eq_right he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := ihb
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionProgram
section
/-! # Execution of the complete physical transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Memory obtained by processing the first rows in order. Guesses are indexed by
row and bit offset; an unrelated team's row has no memory effect. -/
def tableMemory (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) : ℕ → Memory w
  | 0 => m
  | i+1 => (rows i).apply self pub (tableMemory rows self pub m bits i) (bits i)

/-- Public directory address after consuming `i` rows with the indicated stride. -/
def cursorAt (base stride : Word w) (i : ℕ) : Word w :=
  base + i • stride

/-- Numeric conditions for executing a selected row. The sender's comparison and
all read-only arithmetic are checked against the memory after the preceding bits. -/
def Range.allowed (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) : Prop :=
  ∃ role, row.selected self = some role ∧
    ∀ mode, role = some mode → ∀ j < row.width.val, ∀ t : Bank w,
      rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.permits pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem ready_of_allowed {row : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} {s : Bank w}
    (ok : row.allowed self pub m bits) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∃ role, row.selected self = some role ∧ Ready role pub s m bits := by
  obtain ⟨role, sel, allow⟩ := ok
  refine ⟨role, sel, ?_⟩
  intro mode hmode j hj t ht
  have eq (i : Reg) (hi : i.val < 16) : t i = s i := by
    rw [ht i hi.le, Function.update_of_ne (by intro e; subst i; omega)]
  have tr : rangeBank t = row := by
    rw [← hr]
    simp only [rangeBank, eq 8 (by decide), eq 9 (by decide), eq 10 (by decide), eq 11 (by decide),
      eq 12 (by decide), eq 13 (by decide), eq 14 (by decide), eq 15 (by decide)]
  rw [Range.memory_eq hr hself h1 h0]
  exact allow mode hmode j ((congrArg Range.width hr) ▸ hj) t tr
    ((eq 0 (by decide)).trans hself) ((eq 1 (by decide)).trans h1) ((eq 2 (by decide)).trans h0)
    ((ht 16 (by decide)).trans (Function.update_self ..))

/-- Register contents on arrival at row `i`, including the two independent directory cursors. -/
structure AtRow (teamId base count ord : Word w) (i : ℕ) (s : Bank w) : Prop where
  /-- The executing team. -/
  team : s 0 = teamId
  /-- Unit increment word. -/
  one : s 1 = 1
  /-- Word used for zero tag and offset. -/
  zero : s 2 = 0
  /-- Address of the next seven-word descriptor. -/
  baseAddr : s 3 = cursorAt base 7 i
  /-- Total number of rows loaded at startup. -/
  bound : s 4 = count
  /-- Number of completed descriptors. -/
  index : (s 5).val = i
  /-- Address of the next ordinal word. -/
  ordinal : s 6 = cursorAt ord 1 i

private theorem directory_step {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,low,hf⟩ := Decision.run pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_⟩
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

/-- The fixed program reads its two public directory cursors, executes each incident
range on the current team, and produces the ordered memory fold. Its charge is linear
in the number of rows plus payload work on this team alone. -/
theorem table_runs (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m bits
  let Inv := fun i t mt => AtRow self base count ord i t ∧ mt = M i
  let cost := fun i => 19 + decision.depth + (rows i).teamCost self
  obtain ⟨es,a,rs,hc,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
  have init : Inv 0 a m :=
    ⟨⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩,rfl⟩
  have oneStep i (hi : i < count.val) t mt (h : Inv i t mt) :
      ∃ es z mz, Runs pub macros step t mt es z mz ∧ Inv (i+1) z mz ∧ traceCost es ≤ cost i := by
    rcases h with ⟨h, rfl⟩
    obtain ⟨fs,z,r,hz,hf⟩ := directory_step (macros := macros) h hi (table i hi) (bits i) (allowed i hi)
    exact ⟨fs,z,_,r,⟨hz,rfl⟩,hf⟩
  obtain ⟨fs,z,mz,r,hz,hf⟩ := loop_runs 5 4 step count.val cost Inv
    (fun _ _ _ h => ⟨h.1.index, congrArg Fin.val h.1.bound⟩) oneStep 0 (Nat.zero_le _) a m init
  refine ⟨_,z,rs.seq (hz.2 ▸ r),?_⟩
  rw [cost_append]
  have he : (∑ i ∈ Finset.Ico 0 count.val, (cost i + 1)) =
      (20 + decision.depth) * count.val + ∑ i ∈ Finset.range count.val, (rows i).teamCost self := by
    rw [Nat.Ico_zero_eq_range]
    have eq (i : ℕ) : cost i + 1 = (20 + decision.depth) + (rows i).teamCost self := by
      dsimp [cost]; omega
    simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
    ring
  rw [he] at hf
  exact (Nat.add_le_add hc hf).trans (by dsimp [count,self]; omega)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSafe
section
/-!
# Address safety for the transmitted bits of a range

The peer and the ordinal are the ones loaded from the directory. The actual address
program reads the frame and offset arrays in the current memory. Destination separation
preserves these arrays throughout the scan. A data sender still performs its explicit
bit comparison on the real source and the computed physical endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The initial physical routing arrays and their publicly allocated address bounds. -/
structure Schedule (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (pub : Arg → Word w) (m : Memory w) : Prop where
  /-- Values at the actual addresses of the seven frame fields. -/
  frame : f.At (readings pub) (readings m)
  /-- Physical input, frame and header-copy allocations fit the word width. -/
  fit : f.Fits w (readings pub 0)
  /-- The ordered prefix and oriented load tables encode the round-robin schedule. -/
  table : AddressTables fit.three width (readings pub) (readings m)
  /-- Allocated end of the cubic prefix array. -/
  triple : frameField (readings pub) (readings m) 17 + f.teams^3 ≤ 2^w
  /-- Allocated end of the square oriented-load array. -/
  pair : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w
  /-- Both oriented lists and the broadcast fit into each incident physical block. -/
  capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity

/-- Retaining the addressed routing cells preserves every numerical and table fact. -/
theorem Schedule.of_keeps {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m m' : Memory w} (a : Schedule f width pub m)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m')) :
    Schedule f width pub m' :=
  ⟨keep.broadcast a.frame, a.fit, keep.addressTables a.table,
    (keep.field (by decide : 17 ≤ 25)) ▸ a.triple, (keep.field (by decide : 18 ≤ 25)) ▸ a.pair, a.capacity⟩

/-- The finite directory range occupies consecutive in-range ordinals in the appropriate
unordered demand list. -/
structure ScheduledRange (f : BroadcastFrame) (width : Fin f.teams → Fin f.teams → ℕ)
    (r : Range w) : Prop where
  /-- First team is within the physical cluster. -/
  first : r.teamA.val < f.teams
  /-- Second team is within the physical cluster. -/
  second : r.teamB.val < f.teams
  /-- Nonlocal ordinals fit in the endpoint pair's whole demand list. -/
  demand : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤
    Routing.demand width ⟨r.teamA.val, first⟩ ⟨r.teamB.val, second⟩
  /-- Forming an ordinal for any transmitted bit fits in its native word. -/
  word : r.teamA ≠ r.teamB → r.ordinal.val+r.width.val ≤ 2^w

/-- Forming the peer and ordinal registers and then running the complete endpoint-address
routine is safe for any actual bit in the mathematical demand list. -/
theorem endpoint_safe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) (s : Bank w)
    (peer : Reg) (v : Fin f.teams) (hv : (s peer).val = v.val)
    (hd : f.team ≠ v.val) (hword : (s 15).val+(s 16).val < 2^w)
    (hj : (s 15).val+(s 16).val < Routing.demand width ⟨f.team,a.fit.own⟩ v) :
    (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s) := by
  let state := Function.update (Function.update (readings s) (30 : Reg) (readings s peer))
    (31 : Reg) (readings s 15+readings s 16)
  have hs30 : state 30 = v.val := by simpa only [state, Function.update_of_ne (by decide : (30 : Reg) ≠ 31),
    Function.update_self] using (show readings s peer = v.val from hv)
  have hs31 : state 31 = (s 15).val+(s 16).val := Function.update_self ..
  have room := endpointLegRoom f a.frame a.fit a.table a.triple a.pair a.capacity v hd _ hj
  have teams := a.frame.2.1
  have endSafe := endpointAddress_safe (readings pub) (readings m) state
    (teams ▸ a.fit.three) ((m ((pub 0).val+1)).isLt) (by rw [hs30,hs31]; exact room)
  change True ∧ addressOpFits w .add (readings s 15) (readings s 16) ∧ _
  exact ⟨trivial, hword, endSafe⟩

private def remote : Role → Prop
  | .sendData | .receiveA | .receiveB => True
  | _ => False

private def peerReg : Role → Reg
  | .receiveB => 9
  | _ => 10

private def peerWord (r : Range w) : Role → Word w
  | .receiveB => r.teamA
  | _ => r.teamB

/-- The real decision tree chooses the opposite endpoint whenever it dispatches a
nonlocal role, including on the data sender and on both orientations of a shared bit. -/
private theorem selected_remote {r : Range w} {self : Word w} {mode : Role}
    (sel : r.selected self = some (some mode)) (hr : remote mode) :
    r.teamA ≠ r.teamB ∧
      ((self = r.teamA ∧ peerWord r mode = r.teamB) ∨ (self = r.teamB ∧ peerWord r mode = r.teamA)) := by
  change (if r.kind = 0 then
    (if self = r.teamA then (if r.teamA = r.teamB then some (some .sharedHere) else some (some .receiveA))
     else (if self = r.teamB then some (some .receiveB) else some none))
    else if r.kind = 1 then
      (if self = r.teamA then (if r.teamA = r.teamB then some (some .dataHere) else some (some .sendData))
       else (if self = r.teamB then some (some .receiveB) else some none))
    else none) = some (some mode) at sel
  split_ifs at sel <;> simp_all [peerWord, remote]
  all_goals (subst mode; simp_all <;> grind)

private theorem peerReg_eq (r : Range w) (mode : Role) (t : Bank w) (hr : rangeBank t = r) :
    t (peerReg mode) = peerWord r mode := by
  cases mode <;> first | exact congrArg Range.teamA hr | exact congrArg Range.teamB hr

/-- Address safety for the bit in register 16 after loading a well-formed descriptor.
No arithmetic or endpoint acceptance premise appears here. -/
theorem Role.addressSafe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) {r : Range w}
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team) (mode : Role)
    (sel : r.selected self = some (some mode)) (t : Bank w) (hrow : rangeBank t = r)
    (hj : (t 16).val < r.width.val) : mode.addressSafe pub t m := by
  by_cases rem : remote mode
  · obtain ⟨hne, hends⟩ := selected_remote sel rem
    have hp := peerReg_eq r mode t hrow
    have ho : (t 15).val = r.ordinal.val := congrArg (fun (q : Range w) => q.ordinal.val) hrow
    have hw : (t 15).val+(t 16).val < 2^w := by have := span.word hne; omega
    have sd := span.demand hne
    have ep : (endpoint (peerReg mode)).safeReadOnly w (readings pub) (readings m) (readings t) := by
      rcases hends with ⟨rfl,e⟩ | ⟨rfl,e⟩
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamA.val, span.first⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamB.val, span.second⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne) hw
        rw [hf, ho]
        omega
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamB.val, span.second⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamA.val, span.first⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne.symm) hw
        rw [hf, ho]
        have symm (u v : Fin f.teams) : Routing.demand width u v = Routing.demand width v u := by
          by_cases he : u = v
          · subst v; rfl
          · simp [Routing.demand, he, Ne.symm he, min_comm u v, max_comm u v]
        rw [symm]
        omega
    cases mode <;> first | exact ep | trivial
  · cases mode <;> simp_all [remote,Role.addressSafe]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionRowSafety
section
/-! # Endpoint arithmetic and physical sender agreement at a directory row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Address safety for each potentially selected role on every actual prefix memory.
A malformed row need not select a role, and sender equality is established by the
returning comparison. -/
def Range.arithmeticSafe (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w) : Prop :=
  ∀ mode, row.selected self = some (some mode) → ∀ bits : ℕ → Bool, ∀ j < row.width.val,
    ∀ t : Bank w, rangeBank t = row → t 0 = self → t 1 = 1 → t 2 = 0 → t 16 = Fin.ofNat _ j →
      mode.addressSafe pub t (rangeMemory mode pub (row.bank self) m bits j)

private theorem bank_atCursor (s : Bank w) (j : ℕ) (t : Bank w)
    (ht : sameRange (Function.update s 16 (Fin.ofNat _ j)) t) :
    rangeBank t = rangeBank s ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 16 = Fin.ofNat _ j := by
  have h (i : Reg) (hi : i.val < 16) : t i = s i :=
    (ht i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  refine ⟨?_, h 0 (by decide), h 1 (by decide), h 2 (by decide), (ht 16 (by decide)).trans (Function.update_self ..)⟩
  simp only [rangeBank, h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- The frame-level bound supplies the address-safety contract used to invert a scan. -/
theorem Range.safeScan {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) (mode : Role)
    (sel : decision.role s = some (some mode)) : SafeScan mode pub s m := by
  intro bits j hj t ht
  obtain ⟨hb,ha,hone,hzero,hcursor⟩ := bank_atCursor s j t ht
  have width : s 11 = row.width := congrArg Range.width hr
  rw [Range.memory_eq hr hself h1 h0]
  exact safe mode ((Range.role_eq hr hself h1 h0).symm.trans sel) bits j (width ▸ hj) t
    (hb.trans hr) (ha.trans hself) (hone.trans h1) (hzero.trans h0) hcursor

/-- A returned scan verifies the sender's equality for the descriptor, independently of
the scratch registers chosen to read that descriptor. -/
theorem Range.allowed_of_ready {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w}
    {s : Bank w} {bits : ℕ → Bool} {role : Option Role}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : row.selected self = some role) (ok : Ready role pub s m bits) :
    row.allowed self pub m bits := by
  refine ⟨role,sel, ?_⟩
  intro mode he j hj t ht hteam hone hzero hoff
  subst role
  have hs := safe mode sel bits j hj t ht hteam hone hzero hoff
  cases mode with
  | sharedHere | dataHere | receiveA | receiveB => exact hs
  | sendData =>
    refine ⟨hs, ?_⟩
    let v := Function.update s 16 (Fin.ofNat _ j)
    have width : s 11 = row.width := congrArg Range.width hr
    have hcheck := (ok .sendData rfl j (width ▸ hj) v (fun _ _ => rfl)).2
    have hv : rangeBank v = row := (bank_atCursor s j v (fun _ _ => rfl)).1.trans hr
    have heq := ht.trans hv.symm
    have h10 : t 10 = v 10 := congrArg Range.teamB heq
    have h12 : t 12 = v 12 := congrArg Range.source heq
    have h15 : t 15 = v 15 := congrArg Range.ordinal heq
    have h16 : t 16 = v 16 := by simpa [v] using hoff
    rw [Range.memory_eq hr hself h1 h0] at hcheck
    simpa only [endpointNat_eq, h10, h12, h15, h16] using hcheck

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableChoices
section
/-! # Chronological guesses in a public transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- A local shared wire contributes one free bit per slot. A remote wire or a
data-delivery interval contributes no guesses. -/
def Range.choiceBits (row : Range w) (self : Word w) (bits : ℕ → Bool) : List Bool :=
  if row.selected self = some (some .sharedHere) then List.ofFn (fun j : Fin row.width.val => bits j.val) else []

/-- Chronological list of the free shared-wire guesses in a directory prefix. -/
def tableChoiceBits (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | i+1 => tableChoiceBits rows self bits i ++ (rows i).choiceBits self (bits i)

/-- Future row assignments do not change a completed memory prefix. -/
theorem tableMemory_congr (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableMemory, tableMemory, h i (by omega), ih (fun j hj => h j (by omega))]

/-- Future row assignments do not change a completed choice prefix. -/
theorem tableChoiceBits_congr (rows : ℕ → Range w) (self : Word w) {a b : ℕ → ℕ → Bool}
    {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableChoiceBits rows self a i = tableChoiceBits rows self b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableChoiceBits, tableChoiceBits, h i (by omega), ih (fun j hj => h j (by omega))]

/-- The size of the private choice stream is the sum of precisely the locally shared widths. -/
theorem tableChoiceBits_length (rows : ℕ → Range w) (self : Word w) (bits : ℕ → ℕ → Bool) (k : ℕ) :
    (tableChoiceBits rows self bits k).length = ∑ i ∈ Finset.range k,
      if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0 := by
  induction k with
  | zero => simp [tableChoiceBits]
  | succ k ih =>
    by_cases h : (rows k).selected self = some (some .sharedHere) <;>
      simp [tableChoiceBits, ih, Finset.sum_range_succ, Range.choiceBits, h]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
