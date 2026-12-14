-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0193x0
import OAI.Fused.B0235x0
import OAI.Fused.B0207x0
import OAI.Fused.B0207x1
import OAI.Fused.B0022
import OAI.Fused.B0224x1
import Mathlib.Data.Nat.Bits
import OAI.Fused.B0023
import OAI.Fused.B0068
import OAI.Fused.B0061x1
import OAI.Fused.B0083
import Mathlib.Data.List.GetD

-- SOURCE OAI.Computability.BorderVNP.CellBoxDepth
section
/-! # Address and control depths of repeated one-copy tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)
open private wordIs_fitsAddr from OAI.Fused.B0235x0

private theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

private theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuardsSize
section
/-! # Size of the public generator for all sparse record guards

The generator syntax lists each descriptor once. Scratch flags, copy loops
and lane loops affect the sizes of binary fields without replicating the
descriptor in the public stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes needed to add two scoped scratch-management loops. -/
theorem mass_localFlags (len : ℕ) (s : Stmt) : (localFlags len s).mass = 12 + s.mass := by
  simp [localFlags, Stmt.mass, NatExpr.mass]; omega

/-- A public record's static description bound. The numerical copy and lane
multiplicities affect only the binary fields in the emitted command. -/
def Record.guardMassBound : Record → ℕ
  | .profile _ _ w hist routes => 12 + 10000*(w+1)*(hist.length+routes.length+1)
  | _ => 1024

/-- A record's generator uses only the bounded static template above. -/
theorem recordGuard_mass_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).mass ≤ r.guardMassBound := by
  cases r with
  | zero c l p =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).not
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 11 := rfl
    omega
  | equal c l p q =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 45 := rfl
    omega
  | profile c p w hist routes =>
    rw [recordGuard, profileRow, mass_localFlags]
    exact Nat.add_le_add_left (Profile.profileGen_mass_le ..) _
  | box id base copies stride =>
    change 3 ≤ 1024
    decide

/-- The serialized descriptor stream is linear in the total number of static
record nodes times the binary digit length of the largest numeric field. -/
theorem Directory.recordGuards_code_le (D : Directory) :
    D.recordGuards.code.length ≤
      (D.records.length + (D.records.map Record.guardMassBound).sum + 1) *
        (2*D.recordGuards.field.size+10) := by
  apply (Stmt.code_length_le _).trans
  apply Nat.mul_le_mul_right
  rw [Directory.recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h D.records) _) _

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryRecords
section
/-! # Static syntax of the public wiring records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Nodes for the public wiring and profile rows, counting each static row once. -/
def Directory.recordMass (D : Directory) : ℕ :=
  D.records.length + (D.records.map Record.guardMassBound).sum + 1

/-- The numeric iteration counts do not multiply the syntax of a wiring row. -/
theorem Directory.recordGuards_mass_le (D : Directory) : D.recordGuards.mass ≤ D.recordMass := by
  rw [recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _

/-- Scoping temporary guesses adds only the count of allocated flags to the numeric fields. -/
theorem field_localFlags (len : ℕ) (s : Stmt) :
    (localFlags len s).field = max len s.field := by
  simp [localFlags, Stmt.field, NatExpr.field, max_comm]

private theorem portFields {M B : ℕ} {p : Port} (hp : Profile.PortBound M p)
    (hM : M ≤ B) (hB : 1 ≤ B) : (p.expr (.index 1) (.index 0)).field ≤ B := by
  rcases hp with ⟨hb,hc,hl⟩
  simp only [Port.expr, NatExpr.field, max_le_iff]
  omega

/-- The largest wiring literal comes either from a bounded public port or from the
locally allocated prefix rectangle for a histogram. -/
theorem recordGuard_field_le (boxes : List (List Factor)) (r : Record) {M : ℕ}
    (hr : r.GuardBound M) : (recordGuard boxes r).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3+1
  have hB : M+10 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  change _ ≤ B
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · exact portFields hp (by omega) (by omega)
    · change 2 ≤ B; omega
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · rw [Term.fields_equal]
      exact ⟨portFields hp (by omega) (by omega), portFields hq (by omega) (by omega)⟩
    · change 9 ≤ B; omega
  | box id base c stride => exact Nat.zero_le _
  | profile c p w hist routes =>
    obtain ⟨hc,hw,hh,_,hs,hr⟩ := hr
    have hn : Profile.auxSize c hist.length ≤ (M+1)^3 := by
      change hist.length*((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    rw [recordGuard,profileRow,field_localFlags]
    apply max_le (hn.trans ?_) (Profile.profileGen_field_le (Nat.zero_le _) hn hc hw hh hs hr)
    nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- All wiring rows obey a common cubic literal bound. -/
theorem Directory.recordGuards_field_le (D : Directory) {M : ℕ} (h : ∀ r ∈ D.records, r.GuardBound M) :
    D.recordGuards.field ≤ 100*(M+2)^3+1 := by
  apply field_sequence_le
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact recordGuard_field_le _ _ (h _ hr)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryDepth
section
/-! # A single bounded-depth decoder for complete cell programs

Local subtotal flags and copy loops reuse the same control levels. The
outer private-wire guessing loop ends before any checking begins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

private theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetRowsCompact
section
/-! # Static descriptor costs for the reported subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

/-- The one-hot rectangle and its copy loops remain symbolic; a subtotal row has one
static box scan plus a linear number of nodes in the binary output width. -/
theorem row_mass_le (D : Directory) (id : ℕ) (bits : List ℕ) {S : ℕ}
    (h : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    (row D id bits).mass ≤ S + 999*(bits.length+1) := by
  rw [row,mass_localFlags]
  have hi := Prefix.initGen_mass_le 0 D.visitCount
  have hf := finishCount_mass_le 0 ((D.visitCount+1)^2) D.visitCount bits
  simp only [checker,Stmt.mass,← pow_two]
  omega

private theorem init_field {cap B : ℕ} (hc : cap+1 ≤ B) (hB : 2 ≤ B) :
    (Prefix.initGen 0 cap).field ≤ B := by
  let t := Prefix.flagTerm 0 cap (.lit 0) (.index 0)
  have h : t.Fields B := by simp [t,Prefix.flagTerm,Term.Fields,NatExpr.field,hc]
  change max (cap+1) (max (max 0 0) (max t.guard.field t.not.guard.field)) ≤ B
  apply max_le hc (max_le (by simp) ?_)
  exact max_le (Term.guard_field_le _ h (by change 1 ≤ B; omega)) (Term.guard_field_le _ h hB)

/-- Field widths for a single subtotal scan, including the quadratic flag offset. -/
theorem row_field_le (D : Directory) (id : ℕ) (bits : List ℕ) {M : ℕ}
    (hc : D.visitCount ≤ M) (hb : bits.length ≤ M) (ha : ∀ a ∈ bits, a ≤ M)
    (hscan : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤ 10000*(M+2)^3) :
    (row D id bits).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hdim : 16*M+20+(M+1)^2 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have haux : (D.visitCount+1)^2 ≤ (M+1)^2 := by gcongr
  rw [row,field_localFlags]
  simp only [checker,Stmt.field,← pow_two]
  apply max_le (haux.trans (by omega)) (max_le (init_field (by omega) (by omega)) (max_le hscan ?_))
  exact finishCount_field_le 0 _ _ _ (Nat.zero_le _) (by omega) (fun a h => by have := ha a h; omega) (by omega)

end Gadget

/-- Total number of digits explicitly named in all binary gadget reports. -/
def Directory.reportWidth (D : Directory) : ℕ := (D.reportedCounts.map List.length).sum

private theorem sum_zip_le {α : Type} (xs : List α) (f : α × ℕ → ℕ) (w : α → ℕ)
    (S : ℕ) (h : ∀ z ∈ xs.zipIdx, f z ≤ S + 999*(w z.1+1)) :
    (xs.zipIdx.map f).sum ≤ xs.length*S + 999*((xs.map w).sum + xs.length) := by
  have hh (ys : List (α × ℕ)) (hf : ∀ z ∈ ys, f z ≤ S+999*(w z.1+1)) :
      (ys.map f).sum ≤ ys.length*S + 999*((ys.map (w ∘ Prod.fst)).sum + ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := hf y List.mem_cons_self
      have h₂ := ih (fun z hz => hf z (.tail _ hz))
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons]
      rw [Nat.succ_mul ys.length S]
      omega
  have eq : xs.zipIdx.map (w ∘ Prod.fst) = xs.map w := by rw [← List.map_map,List.zipIdx_map_fst]
  simpa only [List.length_zipIdx,eq] using hh _ h

/-- Each ID incurs one static scan; the final comparisons also account for the
sum of the named report widths, without padding them to the maximum width. -/
theorem Directory.subtotalGuards_mass_le (D : Directory) (S : ℕ)
    (h : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    D.subtotalGuards.mass ≤ D.reportedCounts.length*S + 1000*(D.reportWidth + D.reportedCounts.length+1) := by
  rw [subtotalGuards,mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  have bound := sum_zip_le D.reportedCounts (fun z => (Gadget.row D z.2 z.1).mass) List.length S
    (fun z _ => Gadget.row_mass_le D z.2 z.1 (h z.2))
  change _ ≤ _ + 1000*((D.reportedCounts.map List.length).sum + D.reportedCounts.length+1)
  exact (Nat.add_le_add_right (Nat.add_le_add_left bound _) _).trans (by omega)

/-- All report rows use the same numeric scale as their one-copy factor scans. -/
theorem Directory.subtotalGuards_field_le (D : Directory) {M : ℕ} (hc : D.visitCount ≤ M)
    (hb : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M)
    (hscan : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤
      10000*(M+2)^3) : D.subtotalGuards.field ≤ 10000*(M+2)^3 := by
  apply field_sequence_le
  intro t ht
  obtain ⟨⟨bits,id⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,ha⟩ := hb bits (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  exact Gadget.row_field_le _ _ _ hc hl ha (hscan id)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryCompact
section
/-! # Static description size of the complete sparse cell validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- One static site-box sweep. Only the one-copy tables and per-block headers enter
this quantity. The private copy multiplicity is stored as a single literal. -/
def Directory.boxMass (D : Directory) : ℕ := sweepMass (fun f => 10000*f.staticMass) D.blocks

/-- One range scan, one scan per reported gadget ID, and their binary count digits. -/
def Directory.gadgetMass (D : Directory) : ℕ :=
  (D.reportedCounts.length+1)*D.boxMass + 1000*(D.reportWidth+D.reportedCounts.length+1)

/-- Static nodes in the complete validator, including private-wire guessing, all
public wiring guards, the signed factor checks, and all reported subtotal checks. -/
theorem Directory.program_mass_le (D : Directory) (p : ℕ) :
    (D.program p).mass ≤ D.recordMass + D.boxMass + D.gadgetMass + 10 := by
  have hf : (sweep (factorBody 0) D.blocks 0).mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ idx off copy _ ho hi => factorBody_mass_le 0 f idx off copy ho hi)
  have hr : D.rangeGuard.mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ _ off _ _ ho _ => rangeBody_mass_le D.reportedCounts.length f off ho)
  have ht := D.subtotalGuards_mass_le D.boxMass (fun id => sweep_mass_le _ _ _ _
    (fun _ _ f _ idx off copy hj ho _ => Gadget.stepBody_mass_le _ _ id f idx off copy hj ho))
  have hp := D.recordGuards_mass_le
  simp only [program,checkAssignment,countGuards,Stmt.mass,NatExpr.mass,gadgetMass]
  rw [Nat.succ_mul D.reportedCounts.length D.boxMass]
  omega

/-- Source-level numeric restrictions on the complete sparse directory. Bounds on
table arities and row counts control generated Boolean temporary addresses. -/
structure Directory.CompactFields (D : Directory) (p M : ℕ) : Prop where
  /-- Number of initial private wire guesses. -/
  privateWires : p ≤ M
  /-- End of the global occurrence index range for the sparse box traversal. -/
  visits : D.visitCount ≤ M
  /-- Numeric data of public zero, equality and profile descriptors. -/
  records : ∀ r ∈ D.records, r.GuardBound M
  /-- Numeric fields on each resolved one-copy box and its local factor tables. -/
  boxes : ∀ b ∈ D.blocks, b.HeaderBound M ∧ ∀ f ∈ b.factors, f.FieldBound M
  /-- Each binary report has at most the stated number of digits and its wire
  addresses are within the supplied numeric scale. -/
  reports : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M

/-- Each literal in the complete generator is polynomially bounded by the physical
directory parameters, including fields introduced by the private flag rectangles. -/
theorem Directory.program_field_le (D : Directory) (p : ℕ) {M : ℕ} (h : D.CompactFields p M) :
    (D.program p).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hM : M ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hbox := fun b hb => (h.boxes b hb).1
  have visit : 0+(D.blocks.map fun b => b.copies*b.factors.length).sum ≤ M := by simpa only [Nat.zero_add,Directory.visitCount] using h.visits
  have hf := sweep_field_le D.blocks (factorBody 0) 0 hM visit hbox
    (fun b hb f hf idx off copy _ ho hi => factorBody_field_le 0 f idx off copy ((h.boxes b hb).2 _ hf)
      (Nat.zero_le _) ho hi)
  have hr : D.rangeGuard.field ≤ B := sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf _ off _ _ ho _ => rangeBody_field_le D.reportedCounts.length f off ((h.boxes b hb).2 _ hf) ho)
  have ht := D.subtotalGuards_field_le h.visits h.reports (fun id => sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf idx off copy hj ho _ => Gadget.stepBody_field_le _ _ id f idx off copy ((h.boxes b hb).2 _ hf)
      h.visits (by gcongr; exact h.visits) hj ho))
  have hrec := D.recordGuards_field_le h.records
  have hsmall : 100*(M+2)^3+1 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  exact max_le (max_le (h.privateWires.trans hM) (Nat.zero_le _))
    (max_le (hrec.trans hsmall) (max_le hf (max_le hr ht)))

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryBudget
section
/-! # Execution budget of the complete signed cell validator

Source-level bounds on the actual directory fields imply bounds on all addresses
reached by private copies. The resulting degree-ten clock accounts for wire
guesses, every local scratch rectangle, all checks and the signed factor sweep.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Compact directory fields bound all addresses of all expanded factor occurrences,
including copies of a repeated box and outer reported-use wires. -/
theorem Directory.CompactFields.boxBounds {D : Directory} {p M : ℕ} (h : D.CompactFields p M) :
    D.BoxBounds M (4*(M+1)^3) := by
  intro o ho
  rw [← D.blocks_visits] at ho
  obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨i,hi,ho'⟩ := List.mem_flatMap.mp ho
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho'
  obtain ⟨hbase,hstride,hcopies,_⟩ := (h.boxes b hb).1
  have hiM := (List.mem_range.mp hi).le.trans hcopies
  obtain ⟨ht,hf'⟩ := (h.boxes b hb).2 f hf
  refine ⟨ht,?_⟩
  have addr (x : ℕ) (hx : x ≤ M) : b.base + i*b.stride + x ≤ 4*(M+1)^3 := by
    calc
      _ ≤ M + M*M + M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs => exact fun w hw => addr w (hf' w hw)
  | unary w port =>
    obtain ⟨hw,hpb,hpc,_⟩ := hf'
    refine ⟨addr w hw,?_⟩
    calc
      _ = port.base + i*port.copyStride := by simp [Port.atBit]
      _ ≤ M + M*M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]

/-- Complete private binary instruction-stream length for the actual generated
program, in terms of the compact field, descriptor-count and subtotal-count bounds. -/
theorem Directory.program_work_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    work (D.program p) env ≤ 30000*(M+2)^10 := by
  let A := 4*(M+1)^3
  have hM : M ≤ A := by dsimp [A]; nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hguess : work (.loop (.lit p) (.fixed .guess)) env = 2*p := by
    simp [work_loop,NatExpr.eval,Op.bits,List.map_const',Nat.mul_comm]
  have hw := D.recordGuards_work_le env M h.records
  have hb := h.boxBounds
  have hf := factorSweep_work_le D 0 env hb
  have hrg := D.rangeGuard_work_le env hb
  have hs := D.subtotalGuards_work_polynomial env hb h.visits hg le_rfl (fun bits hbits =>
    ⟨(h.reports bits hbits).1, fun b hbit => ((h.reports bits hbits).2 b hbit).trans hM⟩)
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,work_seq,hguess]
  calc
    _ ≤ 2*M + (M*(16000*(M+2)^9) +
          (M*(2*guardCost A (factorNodeBound M)) + (M*guardCost A (factorNodeBound M) + 5000*(M+2)^8))) := by
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h.privateWires)
      apply Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ hr))
      apply Nat.add_le_add (by simpa [A] using hf.trans (Nat.mul_le_mul_right _ h.visits))
      exact Nat.add_le_add (hrg.trans (Nat.mul_le_mul_right _ h.visits)) hs
    _ ≤ _ := by
      dsimp [guardCost,factorNodeBound,A]
      nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5),
        Nat.zero_le (M^6),Nat.zero_le (M^7),Nat.zero_le (M^8),Nat.zero_le (M^9),Nat.zero_le (M^10)]

/-- Every execution branch of the decoded private cell program has this polynomial
clock, including the unary read offsets and terminal fetch. -/
theorem Directory.program_budget_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    budget ((D.program p).expand env) ≤ 150000*(M+2)^10 + 2 := by
  apply (budget_le _).trans
  change 5 * work (D.program p) env + 2 ≤ _
  rw [show 150000 = 5*30000 by decide, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (D.program_work_polynomial p env M h hr hg)) _

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryWire
section
/-! # Typed sparse packets at the team-to-private boundary

Lists are prefixed by their numbers of entries. All natural fields are binary
records. Box contents occur once in the directory, independent of the number
of times or copies in which a box is visited. External wire values occupy a
separate private input stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Length followed by the concatenation of the elements' word sequences. -/
def fieldList {α : Type} (enc : α → List ℕ) (xs : List α) : List ℕ :=
  xs.length :: xs.flatMap enc

/-- Three word fields for a possibly strided assignment-bank port. -/
def port (p : Port) : List ℕ := [p.base,p.copyStride,p.laneStride]

/-- One profile route uses two scalar fields and two ports. -/
def route (r : Route) : List ℕ := [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- One length-prefixed vector of scalar words. -/
def vector (xs : List ℕ) : List ℕ := xs.length :: xs

/-- Tagged representation of one private factor, including its one-copy table. -/
def factor : Factor → List ℕ
  | .truth ws rs => [0] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .sign ws rs => [1] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .gadget ws rs => [2] ++ vector ws ++ vector rs
  | .unary i p => [3,i] ++ port p

/-- Tagged representation of a public sparse record. -/
def record : Record → List ℕ
  | .zero c l p => [0,c,l] ++ port p
  | .equal c l p q => [1,c,l] ++ port p ++ port q
  | .box id base c stride => [2,id,base,c,stride]
  | .profile c p w hist rs => [3,c] ++ port p ++ [w] ++ vector hist ++ fieldList route rs

/-- Complete compact word input to the private evaluator. -/
def words (D : Directory) (privateWires : ℕ) : List ℕ :=
  [privateWires] ++ fieldList (fieldList factor) D.boxes ++ fieldList record D.records ++
    fieldList vector D.reportedCounts

/-- Actual bit framing consumed by the private stack machine. -/
def bits (D : Directory) (privateWires : ℕ) : List Bool :=
  CellMacro.Generator.records ((words D privateWires).map Nat.bits)

/-- The single packed burst delimits the typed packet and leaves external
assignment bits in their physical stack order. -/
def input (D : Directory) (privateWires : ℕ) (external : List Bool) : List Bool :=
  RationalHitting.StackLanguage.codeWord (bits D privateWires) ++ external

/-- A word parser may consume a prefix and return the untouched suffix. -/
abbrev Parser (α : Type) := List ℕ → Option (α × List ℕ)

/-- Read a scalar from the stream. -/
def scalar : Parser ℕ
  | [] => none
  | x::xs => some (x,xs)

/-- Run an element parser exactly the indicated number of times. -/
def many {α : Type} (p : Parser α) : ℕ → Parser (List α)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (a,xs) ← p xs
    let (as,xs) ← many p n xs
    return (a::as,xs)

/-- Parse a length-prefixed list without consuming following fields. -/
def list {α : Type} (p : Parser α) : Parser (List α) := fun xs => do
  let (n,xs) ← scalar xs
  many p n xs

private theorem many_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    many p as.length (as.flatMap enc ++ rest) = some (as,rest) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [many, List.append_assoc, h, ih]

/-- Exact prefix/suffix behavior of a framed list parser. -/
theorem list_append {α : Type} (enc : α → List ℕ) (p : Parser α)
    (h : ∀ a rest, p (enc a ++ rest) = some (a,rest)) (as : List α) (rest : List ℕ) :
    list p (fieldList enc as ++ rest) = some (as,rest) := by
  simpa [list,fieldList,scalar] using many_append enc p h as rest

private theorem vector_append (xs rest : List ℕ) :
    list scalar (vector xs ++ rest) = some (xs,rest) := by
  simpa [fieldList,vector] using list_append (fun a : ℕ => [a]) scalar (fun _ _ => rfl) xs rest

/-- Decode a three-word port. -/
def readPort : Parser Port
  | a::b::c::xs => some (⟨a,b,c⟩,xs)
  | _ => none

private theorem port_append (p : Port) (rest : List ℕ) : readPort (port p ++ rest) = some (p,rest) := rfl

/-- Decode both ports and scalar fields of a route. -/
def readRoute : Parser Route
  | t::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (⟨t,l,p,q⟩,xs)
  | _ => none

private theorem route_append (r : Route) (rest : List ℕ) : readRoute (route r ++ rest) = some (r,rest) := by
  simp [readRoute, route, List.append_assoc, port_append]

private def booleans (xs : List ℕ) : Option (List Bool) :=
  xs.mapM fun x => if x = 0 then some false else if x = 1 then some true else none

private theorem booleans_map (xs : List Bool) : booleans (xs.map Bool.toNat) = some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [booleans] at ih ⊢ <;> rw [ih] <;> rfl

/-- Reject unknown factor tags and Boolean rows with non-Boolean scalar words. -/
def readFactor : Parser Factor
  | 0::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.truth ws (← booleans rs),xs)
  | 1::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.sign ws (← booleans rs),xs)
  | 2::xs => do
    let (ws,xs) ← list scalar xs
    let (rs,xs) ← list scalar xs
    return (.gadget ws rs,xs)
  | 3::i::xs => do
    let (p,xs) ← readPort xs
    return (.unary i p,xs)
  | _ => none

private theorem factor_append (f : Factor) (rest : List ℕ) : readFactor (factor f ++ rest) = some (f,rest) := by
  cases f <;> simp [readFactor,factor,List.append_assoc,vector_append,booleans_map,port_append]

/-- Decode a sparse record and retain all following words. -/
def readRecord : Parser Record
  | 0::c::l::xs => do
    let (p,xs) ← readPort xs
    return (.zero c l p,xs)
  | 1::c::l::xs => do
    let (p,xs) ← readPort xs
    let (q,xs) ← readPort xs
    return (.equal c l p q,xs)
  | 2::id::base::c::stride::xs => some (.box id base c stride,xs)
  | 3::c::xs => do
    let (p,xs) ← readPort xs
    let (w,xs) ← scalar xs
    let (hist,xs) ← list scalar xs
    let (rs,xs) ← list readRoute xs
    return (.profile c p w hist rs,xs)
  | _ => none

private theorem record_append (r : Record) (rest : List ℕ) : readRecord (record r ++ rest) = some (r,rest) := by
  cases r <;> simp [readRecord,record,List.append_assoc,port_append,scalar,vector_append,list_append route _ route_append]

/-- Decode the public row stream, private one-copy descriptions, and reported
subtotal addresses. A well-formed packet has no trailing words. -/
def parse : List ℕ → Option (ℕ × Directory) := fun xs => do
  let (priv,xs) ← scalar xs
  let (boxes,xs) ← list (list readFactor) xs
  let (rs,xs) ← list readRecord xs
  let (reports,xs) ← list (list scalar) xs
  if xs.isEmpty then return (priv,⟨boxes,rs,reports⟩) else none

/-- The parser recovers the complete original directory, with all offsets and multiplicities. -/
theorem parse_words (D : Directory) (priv : ℕ) : parse (words D priv) = some (priv,D) := by
  have hbox := list_append factor readFactor factor_append
  have h1 := list_append (fieldList factor) (list readFactor) hbox D.boxes
  have h2 := list_append record readRecord record_append D.records
  have h3 := list_append vector (list scalar) vector_append D.reportedCounts []
  simp [parse,words,List.append_assoc,scalar,h1,h2] at *
  exact h3 ▸ rfl

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketFields
section
/-! # Numerical fields actually sent in a sparse private cell packet

The typed input stores full source data, including histogram values and gadget identifiers
that can disappear when their Boolean tests are compiled.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Raw factor data include every gadget ID in the stored local table. -/
def FactorFields (f : Factor) (U : ℕ) : Prop :=
  f.FieldBound U ∧ match f with
    | .gadget _ ids => ∀ id ∈ ids, id ≤ U
    | _ => True

/-- Raw records retain all advertised histogram integers and all four fields of every
box reference, even if the corresponding guard performs only a presence test. -/
def RecordFields (r : Record) (U : ℕ) : Prop :=
  r.GuardBound U ∧ match r with
    | .profile _ _ _ hist _ => ∀ count ∈ hist, count ≤ U
    | .box id base copies stride => id ≤ U ∧ base ≤ U ∧ copies ≤ U ∧ stride ≤ U
    | _ => True

/-- Bounds on scalar values and list prefixes of the *stored* directory. The box
conditions quantify over the entire private directory, including unreferenced tables. -/
structure RawFields (D : Directory) (p U : ℕ) : Prop where
  /-- Initial number of internal wire guesses. -/
  privateWires : p ≤ U
  /-- Length prefixes on the three top-level lists. -/
  lengths : D.boxes.length ≤ U ∧ D.records.length ≤ U ∧ D.reportedCounts.length ≤ U
  /-- Per-box factor count, key addresses, row IDs and original port fields. -/
  boxes : ∀ fs ∈ D.boxes, fs.length ≤ U ∧ ∀ f ∈ fs, FactorFields f U
  /-- Every original public record, including its count and range literals. -/
  records : ∀ r ∈ D.records, RecordFields r U
  /-- Width prefix and addresses of each reported binary word. -/
  reports : ∀ bs ∈ D.reportedCounts, bs.length ≤ U ∧ ∀ b ∈ bs, b ≤ U

private abbrev Small (U : ℕ) (xs : List ℕ) : Prop := ∀ x ∈ xs, x ≤ max 3 U

private theorem small_cons {x U : ℕ} {xs : List ℕ} (hx : x ≤ max 3 U) (h : Small U xs) :
    Small U (x::xs) := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

private theorem small_append {U : ℕ} {xs ys : List ℕ} (h : Small U xs) (g : Small U ys) :
    Small U (xs++ys) := by
  intro x hx; rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact g x hx

private theorem small_list {α : Type} {U : ℕ} (f : α → List ℕ) (xs : List α)
    (hlen : xs.length ≤ U) (h : ∀ x ∈ xs, Small U (f x)) : Small U (fieldList f xs) := by
  apply small_cons (hlen.trans (le_max_right ..))
  intro i hi
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp hi
  exact h x hx i hi

private theorem small_vector {xs : List ℕ} {U : ℕ}
    (hl : xs.length ≤ U) (hs : Small U xs) : Small U (vector xs) :=
  small_cons (hl.trans (le_max_right ..)) hs

private theorem port_fields {p : Port} {U : ℕ} (hp : Profile.PortBound U p) : Small U (port p) := by
  rcases hp with ⟨hb,hc,hl⟩
  intro x hx
  simp only [port,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> omega

private theorem factor_fields (f : Factor) {U : ℕ} (h : FactorFields f U) : Small U (factor f) := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,_⟩ := h
    apply small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
    apply small_vector (by simpa using hr)
    intro i hi
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
    cases b with
    | false => exact (show 0 ≤ max 3 U from Nat.zero_le _)
    | true => exact (show 1 ≤ max 3 U by omega)
  | gadget ws ids =>
    obtain ⟨⟨⟨hw,hr⟩,hws⟩,hids⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega)
      (small_vector hw (fun i hi => (hws i hi).trans (le_max_right ..))))
      (small_vector hr (fun i hi => (hids i hi).trans (le_max_right ..)))
  | unary w p =>
    obtain ⟨⟨_,hw,hp⟩,_⟩ := h
    apply small_append _ (port_fields hp)
    intro x hx; simp at hx; omega

private theorem record_fields (r : Record) {U : ℕ} (h : RecordFields r U) : Small U (record r) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := h
    exact small_append (by intro x hx; simp at hx; omega) (port_fields hp)
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := h
    exact small_append (small_append (by intro x hx; simp at hx; omega) (port_fields hp)) (port_fields hq)
  | box id base c stride =>
    obtain ⟨_,hi,hb,hc,hs⟩ := h
    intro x hx; simp [record] at hx; omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,hh,hr,hp,hrs⟩,hvalues⟩ := h
    apply small_append (small_append (small_append (small_append ?_ (port_fields hp)) ?_) ?_) ?_
    · intro x hx; simp at hx; omega
    · intro x hx; simp at hx; omega
    · exact small_vector hh (fun i hi => (hvalues i hi).trans (le_max_right ..))
    · apply small_list _ _ hr
      intro rt ht
      obtain ⟨ht,hl,ho,hc⟩ := hrs rt ht
      apply small_append (small_append ?_ (port_fields ho)) (port_fields hc)
      intro x hx; simp at hx; omega

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReader
section
/-! # Finite-stack readers of literal cell-packet prefixes

Each reader consumes its own prefix and appends its canonical output in reverse order on an
independent stack. Three counter stacks suffice for the nested length-prefixed lists in the
packet. The running-time bound charges only the consumed prefix. An enclosing reader can keep
its loop count live across every child call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

/-- Public input, reverse output, three word-processing registers, and bounded nesting slots. -/
inductive Register where
  | input | output | control | digits | scratch | counter (k : Fin 3)
  deriving DecidableEq, Fintype

/-- Canonical state at a reader boundary. The caller owns the unused counter stacks. -/
def bank (src out : List Bool) (ct : Fin 3 → List Bool) : Store Register
  | .input => src
  | .output => out
  | .counter k => ct k
  | _ => []

/-- Actual per-field bit serialization, preserving the marker and binary terminator. -/
def wire (ns : List ℕ) := CellMacro.Generator.records (ns.map Nat.bits)

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (n : ℕ) (ns : List ℕ) :
    wire (n::ns) = true :: (codeWord n.bits ++ wire ns) := rfl

@[simp] theorem wire_append (ns ms : List ℕ) : wire (ns++ms) = wire ns ++ wire ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih, List.append_assoc]

/-- A program on fixed finite stacks; the declared counter slots are its only additional
clean-register requirements. The output accumulator and unread suffix may have any length. -/
structure Reader {α : Type} (src dst : α → List Bool) (clean : Finset (Fin 3)) where
  /-- Static finite program. -/
  program : Program Register
  /-- Absolute factor in its quadratic prefix-length clock. -/
  scale : ℕ
  /-- Exact operational behavior on any correctly serialized prefix. -/
  runs (a : α) (rest out : List Bool) (ct : Fin 3 → List Bool) (h : ∀ k ∈ clean, ct k = []) :
    ∃ c ≤ scale * ((src a).length+1)^2,
      Runs program (bank (src a ++ rest) out ct) (bank rest ((dst a).reverse ++ out) ct) c

namespace Reader

variable {α β : Type} {src dst src' dst' : α → List Bool} {K L : Finset (Fin 3)}

/-- Transport both physical encodings by pointwise equality. -/
def castCode (p : Reader src dst K) (hs : ∀ a, src a = src' a) (hd : ∀ a, dst a = dst' a) :
    Reader src' dst' K :=
  ⟨p.program,p.scale,fun a rest out ct h => by simpa only [← hs a, ← hd a] using p.runs a rest out ct h⟩

/-- Use a verified physical routine on a component of a structured payload. -/
def on (p : Reader src dst K) (f : β → α) : Reader (src ∘ f) (dst ∘ f) K :=
  ⟨p.program,p.scale,fun b => p.runs (f b)⟩

/-- Two consecutive prefix readers emit their outputs in chronological order. -/
def followed (p : Reader src dst K) (q : Reader src' dst' L) :
    Reader (fun a => src a ++ src' a) (fun a => dst a ++ dst' a) (K ∪ L) where
  program := .seq p.program q.program
  scale := p.scale+q.scale
  runs a rest out ct h := by
    obtain ⟨u,hu,ru⟩ := p.runs a (src' a ++ rest) out ct (fun k hk => h k (Finset.mem_union_left _ hk))
    obtain ⟨v,hv,rv⟩ := q.runs a rest ((dst a).reverse ++ out) ct (fun k hk => h k (Finset.mem_union_right _ hk))
    refine ⟨v+u,?_,?_⟩
    · simp only [List.length_append, Nat.add_mul]
      have hp := Nat.mul_le_mul_left p.scale (Nat.pow_le_pow_left (show (src a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      have hq := Nat.mul_le_mul_left q.scale (Nat.pow_le_pow_left (show (src' a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      omega
    · simpa only [List.append_assoc, List.reverse_append] using Runs.seq ru rv

/-- Emit a finite constant while leaving the input untouched. -/
def literal (w : List Bool) : Reader (fun _ : α => []) (fun _ => w) ∅ where
  program := pushWord .output w.reverse
  scale := w.length+1
  runs a rest out ct _ := by
    refine ⟨w.length+1,by simp,?_⟩
    have hr := pushWord_runs Register.output w.reverse (bank rest out ct)
    have he : Function.update (bank rest out ct) Register.output (w.reverse ++ out) = bank rest (w.reverse ++ out) ct := by
      funext k; cases k <;> rfl
    simpa only [List.nil_append, List.length_reverse, he, bank] using hr

/-- Strengthening the clean-counter precondition reuses the identical program and clock. -/
def reserve (p : Reader src dst K) (h : K ⊆ L) : Reader src dst L :=
  ⟨p.program,p.scale,fun a rest out ct hc => p.runs a rest out ct (fun k hk => hc k (h hk))⟩

end Reader

/-- A static expansion of each output symbol; a product or list frame adds one quote layer. -/
abbrev Emit := Bool → List Bool

/-- Push one CQF quote layer inside the current output-bit expansion. -/
def underQuote (emit : Emit) (b : Bool) : List Bool := emit true ++ emit b

/-- Translate the first component of a CQF pair and its delimiter at the parent quote depth. -/
theorem flatMap_quote (emit : Emit) (w : List Bool) :
    (quoteBits w).flatMap emit = w.flatMap (underQuote emit) ++ emit false := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih, underQuote, List.append_assoc]

/-- Complete records as a list of nonempty prefixes have at least one bit per element. -/
theorem length_le_flat {α : Type} (src : α → List Bool) (xs : List α)
    (hp : ∀ x, 0 < (src x).length) : xs.length ≤ (xs.flatMap src).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hp a
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryTyped
section
/-! # Internal typed representation for the fixed private packet translator

A canonical packet is decoded once from its public transport framing. Finite
stack procedures use tagged sums for constructors and self-delimiting pairs
and lists for their variable data. None of these internal tags are additional
public advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Typed

open ExactQuantumFactoring.BitStackProgram

/-- Encodings of repeated scalar fields and Boolean table entries. -/
abbrev naturals := listCode Nat.bits
/-- Boolean table entry list encoding. -/
abbrev booleans := listCode Procedure.boolCode

/-- Internal triple for a port. -/
def portFields (p : Port) : ℕ × ℕ × ℕ := (p.base,p.copyStride,p.laneStride)

/-- Bit-stack tuple encoding of the physical port. -/
def port (p : Port) := prodCode Nat.bits (prodCode Nat.bits Nat.bits) (portFields p)

/-- Internal tuple for a profile route. -/
def routeFields (r : Route) : ℕ × ℕ × Port × Port := (r.term,r.lanes,r.original,r.compact)

/-- Bit-stack tuple encoding of a compact route. -/
def route (r : Route) := prodCode Nat.bits (prodCode Nat.bits (prodCode port port)) (routeFields r)

/-- Right-associated tagged union of the four private factor payloads. -/
abbrev FactorFields := (List ℕ × List Bool) ⊕ (List ℕ × List Bool) ⊕ (List ℕ × List ℕ) ⊕ (ℕ × Port)

/-- Tags for Boolean, sign, gadget, and unary-position factors, respectively. -/
def factorFields : Factor → FactorFields
  | .truth ws rs => .inl (ws,rs)
  | .sign ws rs => .inr (.inl (ws,rs))
  | .gadget ws rs => .inr (.inr (.inl (ws,rs)))
  | .unary i p => .inr (.inr (.inr (i,p)))

/-- Bit-stack encoding used for a private one-copy factor. -/
def factor (f : Factor) := sumCode (prodCode naturals booleans) (sumCode (prodCode naturals booleans)
  (sumCode (prodCode naturals naturals) (prodCode Nat.bits port))) (factorFields f)

/-- Right-associated tagged union of the four sparse public record payloads. -/
abbrev RecordFields := (ℕ × ℕ × Port) ⊕ (ℕ × ℕ × Port × Port) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕
  (ℕ × Port × ℕ × List ℕ × List Route)

/-- Tags for zero, equality, site-box, and profile records, respectively. -/
def recordFields : Record → RecordFields
  | .zero c l p => .inl (c,l,p)
  | .equal c l p q => .inr (.inl (c,l,p,q))
  | .box id base c stride => .inr (.inr (.inl (id,base,c,stride)))
  | .profile c p w h rs => .inr (.inr (.inr (c,p,w,h,rs)))

/-- Bit-stack encoding of an individual public sparse record. -/
def record (r : Record) := sumCode (prodCode Nat.bits (prodCode Nat.bits port))
  (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode port port)))
    (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (prodCode Nat.bits (prodCode port (prodCode Nat.bits (prodCode naturals (listCode route))))))) (recordFields r)

/-- Typed encoding of the boxes, records and reported subtotal bit addresses. -/
def directory (D : Directory) := prodCode (listCode (listCode factor))
  (prodCode (listCode record) (listCode naturals)) (D.boxes,D.records,D.reportedCounts)

/-- Internal typed input for the physical private validator compiler. -/
def input : ℕ × Directory → List Bool := prodCode Nat.bits directory

end CellSparse.Packet.Typed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBoxFactors
section
/-! # Private one-copy factors for the initial cells

Boolean rows and selected unary uses are read directly from the fine site's wire lanes.
Each lane points into the concatenation of the cell's private guessed wires and its
supplied boundary/port bits. Copy visits reuse one stored factor at the advertised stride.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The private guessed slab followed by the cell's supplied arguments. -/
noncomputable def stride := guessedSize N cell c + suppliedSize N cell c

/-- An individual fine input has one actual relative address within this cell copy. -/
noncomputable def lane (v : {v : N.Site // cell v = c}) :
    CellBox.Lane N v.val → Fin (stride N cell c)
  | .inl ⟨e,k⟩ => finSumFinEquiv (wire N cell c edgeID portID v e k)
  | .inr ⟨p,k⟩ => finSumFinEquiv (.inr (port N cell c edgeID portID v p k))

/-- The bank of a cell copy is obtained by concatenation, so that a shared internal
wire always reads the same bit at its two endpoints. -/
noncomputable def copyBits (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (i : Fin (stride N cell c)) : Bool :=
  (finSumFinEquiv.symm i).elim g x

/-- A Boolean check is a local table. A unary factor tests its actual selected wire
against the use bit supplied for this copy in the external report. -/
inductive Rule (N : Network D P bits) (v : N.Site) where
  | truth (table : (CellBox.Lane N v → Bool) → Bool)
  | unary (selected : CellBox.Lane N v) (report : Port)

/-- Truth-table rows in little-endian lane order, with the empty-input row included. -/
noncomputable def boolRows {L : Type} {d : ℕ} (order : L ≃ Fin d) (f : (L → Bool) → Bool) : List Bool :=
  List.ofFn fun k : Fin (2^d) => f (fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l)))

/-- Actual private factor passed to the sparse cell reader. The source order and
relative addresses are fixed independently of the copy count. -/
noncomputable def ruleFactor (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val))) :
    Rule N v.val → Factor
  | .truth f => .truth (List.ofFn fun i => (lane N cell c edgeID portID v (order.symm i)).val)
      (boolRows order f)
  | .unary l report => .unary (lane N cell c edgeID portID v l).val report

/-- Truth of the private factor on an actual assignment at the given offset and copy. -/
noncomputable def accepts (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) :
    Rule N v.val → Bool
  | .truth f => f (fun l => bank (off+(lane N cell c edgeID portID v l).val))
  | .unary l report => bank (off+(lane N cell c edgeID portID v l).val) == bank (report.atBit copy 0)

/-- The local sparse reader passes exactly the specified Boolean table or unary use
check at the physical addresses. Such initial factors have neither a sign nor a gadget ID. -/
theorem observe_rule (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (a : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) :
    (ruleFactor N cell c edgeID portID v order a).observe bank off copy =
      if accepts N cell c edgeID portID v bank off copy a then some (false,none) else none := by
  cases a with
  | unary l report => simp [ruleFactor,Factor.observe,accepts]
  | truth f =>
    let addr (i) := (lane N cell c edgeID portID v (order.symm i)).val
    let bs (i) := finTwoEquiv.symm (bank (off+addr i))
    let row := finFunctionFinEquiv bs
    have hw : word bank ((List.ofFn addr).map (off + ·)) = row.val := by
      rw [List.map_ofFn]
      exact CellSparse.word_ofFn _ _
    have hf : (boolRows order f)[row.val]? = some (f fun l => bank (off+(lane N cell c edgeID portID v l).val)) := by
      rw [List.getElem?_eq_getElem (by simpa only [boolRows,List.length_ofFn] using row.isLt)]
      simp only [boolRows,List.getElem_ofFn,Fin.eta,row,bs,addr,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    change (if (boolRows order f)[word bank ((List.ofFn addr).map (off + ·))]? = some true
      then some (false,none) else none) = _
    rw [hw,hf]
    cases hb : f (fun l => bank (off+(lane N cell c edgeID portID v l).val)) <;> simp [accepts,hb]

/-- The serialized one-copy factor uses at most fourteen scalar words at degree three.
Unary uses need one relative wire address and the three fields of the report port. -/
theorem factor_words_le (v : {v : N.Site // cell v = c})
    (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (degree : Fintype.card (CellBox.Lane N v.val) ≤ 3) (a : Rule N v.val) :
    (Packet.factor (ruleFactor N cell c edgeID portID v order a)).length ≤ 14 := by
  cases a with
  | unary => simp [Packet.factor,Packet.port,ruleFactor]
  | truth =>
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) degree
    simp only [Packet.factor,Packet.vector,ruleFactor,boolRows,List.length_append,List.length_cons,
      List.length_nil,List.length_map,List.length_ofFn]
    omega

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryBoxRebase
section
/-! # Relocating site-local box references into the merged cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Move the box ordinal into its cell-wide interval. All physical wire addresses,
copy counts, strides, selector data and route descriptions stay on the same rows. -/
def Record.rebaseBox (offset : ℕ) : Record → Record
  | .box id base copies stride => .box (offset+id) base copies stride
  | r => r

/-- Every reference made by this row belongs to the given box directory. -/
def Record.BoxRefFits (r : Record) (len : ℕ) : Prop :=
  match r with
  | .box id .. => id < len
  | _ => True

/-- Prefix relocation maps each valid local ordinal into the enlarged directory. -/
theorem Record.rebaseBox_refFits (r : Record) {offset n total : ℕ} (h : r.BoxRefFits n)
    (span : offset+n ≤ total) : (r.rebaseBox offset).BoxRefFits total := by
  cases r <;> simp_all [rebaseBox,BoxRefFits]; omega

/-- The public guard's structural weight is independent of the numerical box ordinal. -/
theorem Record.rebaseBox_guardMassBound (r : Record) (offset : ℕ) :
    (r.rebaseBox offset).guardMassBound = r.guardMassBound := by cases r <;> rfl

/-- At a common numeric field scale, valid local ordinals remain within range after
prefix relocation. The other scalar and list fields retain their original bounds. -/
theorem Packet.recordFields_rebaseBox (r : Record) {offset n U : ℕ} (h : RecordFields r U)
    (href : r.BoxRefFits n) (span : offset+n ≤ U+1) : RecordFields (r.rebaseBox offset) U := by
  cases r with
  | box id base copies stride =>
    obtain ⟨_,_,hb,hc,hs⟩ := h
    change id < n at href
    exact ⟨trivial, by omega, hb, hc, hs⟩
  | _ => exact h

/-- Rebase all rows of one site against the common box table. -/
def Directory.rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ) : Directory :=
  ⟨merged,D.records.map (Record.rebaseBox offset),D.reportedCounts⟩

/-- Relocated ordinals select the original one-copy factors, including in a directory
assembled by an arbitrary stable site scan. The factor sweeps therefore retain their
physical bases, multiplicities, strides, local order, and signed table contents. -/
theorem Directory.blocks_rebaseBoxes_of_getD (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).blocks = D.blocks := by
  simp only [rebaseBoxes,blocks,List.filterMap_map]
  apply List.filterMap_congr
  intro r hr
  cases r with
  | box id base copies stride =>
    have eq := get id (h _ hr)
    change some (⟨base,copies,stride,merged.getD (offset+id) []⟩ : BoxBlock) =
      some ⟨base,copies,stride,D.boxes.getD id []⟩
    rw [eq]
  | _ => rfl

/-- Every local block is resolved identically after inserting earlier and later
sites into the cell packet. The ordinal offset is exactly the preceding list length. -/
theorem Directory.blocks_rebaseBox (D : Directory) (pre post : List (List Factor))
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).blocks = D.blocks := by
  apply D.blocks_rebaseBoxes_of_getD _ _ h
  intro i hi
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hi]

/-- The list of public record validity checks before and after relocation agrees on
every physical bank. A valid reference still denotes an actual directory entry. -/
theorem Directory.records_valid_rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (span : offset+D.boxes.length ≤ merged.length) :
    (∀ r ∈ (D.rebaseBoxes merged offset).records, r.Valid merged bank) ↔
      ∀ r ∈ D.records, r.Valid D.boxes bank := by
  have hr (r : Record) (hm : r ∈ D.records) : (r.rebaseBox offset).Valid merged bank ↔ r.Valid D.boxes bank := by
    cases r with
    | box id base copies stride =>
      have hi : id < D.boxes.length := h _ hm
      change offset+id < merged.length ↔ id < D.boxes.length
      omega
    | _ => rfl
  constructor
  · intro yes r hm; exact (hr r hm).mp (yes _ (List.mem_map.mpr ⟨r,hm,rfl⟩))
  · intro yes r hm
    change r ∈ D.records.map (Record.rebaseBox offset) at hm
    obtain ⟨orig,horig,rfl⟩ := List.mem_map.mp hm
    exact (hr orig horig).mpr (yes orig horig)

/-- The site contribution to the signed cell weight is invariant under genuine
prefix rebasing, with identical incoming physical bits and advertised subtotals. -/
theorem Directory.weight_rebaseBox (D : Directory) (pre post : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).weight bank = D.weight bank := by
  let E := D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length
  have ho : E.occurrences = D.occurrences := by
    rw [← E.blocks_visits,← D.blocks_visits]
    exact congrArg (List.flatMap BoxBlock.visits) (D.blocks_rebaseBox pre post h)
  have hv := D.records_valid_rebaseBoxes (pre ++ D.boxes ++ post) pre.length bank h (by simp)
  change E.weight bank = D.weight bank
  unfold Directory.weight Directory.observations
  rw [ho]
  change (∀ r ∈ E.records, r.Valid E.boxes bank) ↔ _ at hv
  cases D.occurrences.mapM (fun occ => occ.factor.observe bank occ.offset occ.copy) with
  | none => rfl
  | some obs =>
    dsimp only
    by_cases cond : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have yes : (∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs :=
        ⟨hv.mpr cond.1,cond.2⟩
      rw [ite_eq_left yes, ite_eq_left cond]
    · have no : ¬ ((∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs) :=
        fun yes => cond ⟨hv.mp yes.1,yes.2⟩
      rw [ite_eq_right no, ite_eq_right cond]

end CellSparse

end BorderVNP
end Computability
end OAI
end
