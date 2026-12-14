-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0235x1
import OAI.Fused.B0245
import OAI.Computability.BorderVNP.CellEmitRange
import OAI.Fused.B0095
import OAI.Fused.B0068
import Mathlib.Tactic.FinCases
import OAI.Fused.B0224x1
import OAI.Fused.B0234
import OAI.Fused.B0235x0
import OAI.Fused.B0125

-- SOURCE OAI.Computability.BorderVNP.PackedGridDirectory
section
/-! # One private box directory for all copies at an initial grid cell

The directory orders its fine sites by their original names. It stores each site's local
factor once and uses one public repeat record for the bottom bundle. Actual `Packet.factor`
and `Packet.fieldList` word lengths bound its private description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Ascending fine site names among the sites retained in this cell. -/
noncomputable def siteList : List {v : N.Site // cell v = c} := by
  let order := (Function.Embedding.subtype (fun v => cell v = c)).trans siteID
  letI := LinearOrder.lift' order order.injective
  exact List.ofFn ((Fintype.orderIsoFinOfCardEq _ rfl).toEquiv)

omit [Fintype P] in
@[simp] theorem siteList_length :
    (siteList N cell c siteID).length = Fintype.card {v : N.Site // cell v = c} := List.length_ofFn

omit [Fintype P] in
@[simp] theorem mem_siteList (v : {v : N.Site // cell v = c}) :
    v ∈ siteList N cell c siteID := by
  unfold siteList
  rw [List.mem_ofFn]
  exact Equiv.surjective _ v

variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Each local factor occurs exactly once in the stored one-copy description. -/
noncomputable def factors : List Factor :=
  (siteList N cell c siteID).map (fun v => ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v))

/-- The private one-copy box is repeated by one public record at the actual per-copy
assignment stride. A unary factor can refer to copy-indexed report bits outside the box. -/
noncomputable def directory (copies : ℕ) : Directory where
  boxes := [factors N cell c siteID edgeID portID rules]
  records := [.box 0 0 copies (stride N cell c)]
  reportedCounts := []

/-- Reading the public repeat record visits each stored factor at its own copy offset. -/
theorem directory_occurrences (copies : ℕ) :
    (directory N cell c siteID edgeID portID rules copies).occurrences =
      (List.range copies).flatMap (fun i => (siteList N cell c siteID).map fun v =>
        (⟨ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v),
          i*stride N cell c,i⟩ : Occurrence)) := by
  simp [Directory.occurrences,directory,factors,List.map_map,Function.comp_def]

private theorem mapM_present {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h,Option.pure_def]
    | some y =>
      cases hr : xs.mapM f with
      | none => simp_all [List.mapM_cons,Option.pure_def]
      | some ys => simp_all [List.mapM_cons,Option.pure_def]

/-- A cell's complete private pass condition checks every fine Boolean factor and
reported unary use in every actual copy of the physical bundle. -/
theorem directory_accepts (copies : ℕ) (bank : ℕ → Bool) :
    ((directory N cell c siteID edgeID portID rules copies).observations bank).isSome = true ↔
      ∀ i < copies, ∀ v : {v : N.Site // cell v = c},
        accepts N cell c edgeID portID v bank (i*stride N cell c) i (rules v) = true := by
  rw [Directory.observations,mapM_present,directory_occurrences]
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro hh i hi v
    have hp := hh _ i hi v (mem_siteList N cell c siteID v) rfl
    rw [observe_rule] at hp
    simpa using hp
  · rintro h _ i hi v _ rfl
    rw [observe_rule]
    simp [h i hi v]

/-- The entire private one-copy payload takes at most one length word plus fourteen
words per fine site. It is stored once at any positive or zero repeat count. -/
theorem box_words_le (degree : ∀ v : {v : N.Site // cell v = c}, Fintype.card (CellBox.Lane N v.val) ≤ 3) :
    (Packet.fieldList Packet.factor (factors N cell c siteID edgeID portID rules)).length ≤
      1 + 14*Fintype.card {v : N.Site // cell v = c} := by
  unfold Packet.fieldList factors
  rw [List.length_cons,List.length_flatMap,List.map_map]
  have hh := List.sum_le_sum (l := siteList N cell c siteID) (g := Function.const _ 14)
    (fun v _ => factor_words_le N cell c edgeID portID v (Fintype.equivFin _) (degree v) (rules v))
  simp only [List.map_const,List.sum_replicate,siteList_length,nsmul_eq_mul] at hh
  rw [Nat.add_comm 1, Nat.mul_comm 14]
  apply Nat.succ_le_succ
  convert! hh using 1

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileEmitFields
section
/-! # Decoding the typed payload of a profile record

The transport contains a binary selector width. Every crossing profile's selector
has width at most the length of its histogram. A finite procedure can therefore
recover a unary iteration bound from the histogram and clip the binary field to it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.ProfileData

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

/-- Typed payload of the fourth public record constructor. -/
abbrev Data := ℕ × Port × ℕ × List ℕ × List Route

/-- Native product/list encoding after the profile tags have been consumed. -/
def code : Data → List Bool :=
  prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))

/-- Physical wire-port triple, read from its existing encoding. -/
noncomputable def portFields : Procedure Typed.port (prodCode Nat.bits (prodCode Nat.bits Nat.bits)) Typed.portFields :=
  (Procedure.identity _).precompose Typed.portFields

/-- Route identifier, width, and the two physical ports. -/
noncomputable def routeFields : Procedure Typed.route (prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port)))
    Typed.routeFields := (Procedure.identity _).precompose Typed.routeFields

variable {α : Type} {ea : α → List Bool} {d : α → Data}

/-- Number of original copies in the reported profile. -/
noncomputable def copies (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).1) :=
  (Procedure.first ..).comp p

/-- Selector port. -/
noncomputable def selector (p : Procedure ea code d) : Procedure ea Typed.port (fun x => (d x).2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp p)

/-- Number of selector lanes, represented in binary. -/
noncomputable def width (p : Procedure ea code d) : Procedure ea Nat.bits (fun x => (d x).2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p))

/-- List of announced multiplicities in term order. -/
noncomputable def histogram (p : Procedure ea code d) : Procedure ea Typed.naturals (fun x => (d x).2.2.2.1) :=
  (Procedure.first ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Ordered physical route records. -/
noncomputable def routes (p : Procedure ea code d) : Procedure ea (listCode Typed.route) (fun x => (d x).2.2.2.2) :=
  (Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp ((Procedure.second ..).comp p)))

/-- Recover a unary term count from the explicit histogram. -/
noncomputable def terms (p : Procedure ea code d) : Procedure ea unaryCode (fun x => (d x).2.2.2.1.length) :=
  (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp (histogram p)

/-- Obtain the unary selector width bounded by the number of terms. -/
noncomputable def clippedWidth (p : Procedure ea code d) :
    Procedure ea unaryCode (fun x => min (d x).2.2.2.1.length (d x).2.2.1) :=
  Procedure.clippedUnary.comp ((terms p).pair (width p))

/-- For the binary width of the actual crossing profiles, clipping gives the original width. -/
theorem crossing_width (A : ℕ) : min A (Nat.clog 2 A) = Nat.clog 2 A :=
  min_eq_right (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : A ≤ 2^A))

end CellSparse.Packet.Emit.ProfileData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTypedRecordSize
section
/-! # Encoded size of one isolated public wiring record

The variable integer fields cost their binary widths. The number of fields is
the true scalar count in the transport format, including the advertised
histogram values and the routes in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem list_length_le {T : Type} (e : T → List Bool) (xs : List T) (L : ℕ)
    (h : ∀ x ∈ xs, (e x).length ≤ L) : (listCode e xs).length ≤ xs.length*(2*L+2)+1 := by
  simpa using listCode_length_map_bound e id xs L h

private theorem port_length_le (p : Port) {U : ℕ} (hp : Profile.PortBound U p) :
    (Typed.port p).length ≤ 5*U.size+2 := by
  obtain ⟨hb,hc,hl⟩ := hp
  have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hl
  simp only [Typed.port,Typed.portFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

/-- For a fixed number of fields in each source record, only a logarithmic input
reaches the individual leaf serializer on that record. -/
theorem typed_record_length_of_field_count (D : Directory) (p : ℕ) {U B : ℕ}
    (h : RawFields D p U) (hrows : ∀ r ∈ D.records, (record r).length ≤ B) :
    ∀ r ∈ D.records, (Typed.record r).length ≤ 64*B*(U.size+1) := fun r hr =>
  (typed_record_length r (h.records r hr)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hrows _ hr)))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadScalar
section
/-! # Reading the actual binary word framing of a sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)


private def view (s : Store Register) (dst : Register) (src acc token : List Bool) :=
  Function.update (Function.update (Function.update s Register.input src) dst acc) Register.control token

private theorem write_source (s : Store Register) (dst : Register) (hd : dst ≠ Register.input)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) Register.input xs = view s dst xs acc token := by
  funext k; by_cases hi : k = Register.input <;> by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_target (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) dst xs = view s dst src xs token := by
  funext k; by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_token (s : Store Register) (dst : Register) (src acc token xs : List Bool) :
    Function.update (view s dst src acc token) Register.control xs = view s dst src acc xs := Function.update_idem ..

private def part (dst : Register) (emit : Emit) (b : Bool) : Program Register :=
  .seq (pushWord dst (emit b).reverse) (.push Register.control true)

private def tick (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip (.cases Register.input .skip (part dst emit false) (part dst emit true)) .skip

private def wordLoop (dst : Register) (emit : Emit) : Program Register :=
  .loop Register.control (tick dst emit) (tick dst emit)

private def cost (emit : Emit) : List Bool → ℕ
  | [] => 4
  | b :: bs => cost emit bs + (emit b).length + 5

private theorem part_run (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (emit : Emit) (b : Bool) (src acc : List Bool) :
    Runs (part dst emit b) (view s dst src acc []) (view s dst src ((emit b).reverse ++ acc) [true])
      ((emit b).length+2) := by
  have hr := pushWord_runs dst (emit b).reverse (view s dst src acc [])
  simp only [view, Function.update_of_ne hd, Function.update_self, List.length_reverse] at hr
  change Runs _ _ (Function.update (view s dst src acc []) dst _) _ at hr
  rw [write_target s dst hd] at hr
  have ht := Runs.push (view s dst src ((emit b).reverse ++ acc) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst src ((emit b).reverse ++ acc) [true]) _ at ht
  have h := Runs.seq hr ht
  rw [show 1 + ((emit b).length+1) = (emit b).length+2 by omega] at h
  exact h

private theorem loop_run (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (bs rest acc : List Bool) :
    Runs (wordLoop dst emit) (view s dst (codeWord bs ++ rest) acc [true])
      (view s dst rest ((bs.flatMap emit).reverse ++ acc) []) (cost emit bs) := by
  induction bs generalizing acc with
  | nil =>
    let u := view s dst (true :: rest) acc []
    have hr : Runs (tick dst emit) u (view s dst rest acc []) 2 := by
      apply Runs.cases_true (xs := rest)
      · simp [u,view,hi.symm]
      · simpa only [u,write_source s dst hi] using Runs.skip (view s dst rest acc [])
    apply Runs.loop_true (xs := []) (a := 2) (b := 1)
    · rfl
    · simpa only [u, codeWord, List.singleton_append, write_token] using hr
    · exact Runs.loop_nil rfl
  | cons b bs ih =>
    let src := codeWord bs ++ rest
    have hr : Runs (tick dst emit) (view s dst (false::b::src) acc [])
        (view s dst src ((emit b).reverse ++ acc) [true]) ((emit b).length+4) := by
      apply Runs.cases_false (xs := b::src)
      · simp [view,hi.symm]
      · rw [write_source s dst hi]
        cases b with
        | false => apply Runs.cases_false (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit false src acc
        | true => apply Runs.cases_true (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit true src acc
    have ht := ih ((emit b).reverse ++ acc)
    have hh := Runs.loop_true (p := tick dst emit) (xs := []) (s := view s dst (false::b::src) acc [true])
      (by rfl : view s dst (false::b::src) acc [true] Register.control = true :: []) (by simpa only [write_token] using hr) ht
    simpa only [src, cost, wordLoop, codeWord, List.cons_append, List.flatMap_cons,
      List.reverse_append, List.append_assoc, Nat.add_assoc] using hh

private theorem cost_bound (emit : Emit) (w : List Bool) :
    cost emit w+2 ≤ (max (emit false).length (emit true).length+6)*(w.length+1) := by
  induction w with
  | nil => simp [cost]
  | cons b bs ih =>
    have hb : (emit b).length ≤ max (emit false).length (emit true).length := by cases b <;> simp
    simp only [cost, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Parse one row marker, its quoted binary payload and its terminator. The supplied static
map expands each payload bit directly to the appropriate output framing. -/
def readScalarCode (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip .skip (.seq (.push Register.control true) (wordLoop dst emit))

/-- The scalar reader preserves the suffix, emits exactly the payload bits and returns its
control stack to empty. It can instead load the reversed payload onto the digit scratch stack. -/
theorem readScalarCode_runs (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (w rest : List Bool) (hsrc : s Register.input = true :: (codeWord w ++ rest)) (hctrl : s Register.control = []) :
    ∃ c ≤ (max (emit false).length (emit true).length + 6)*(w.length+1),
    Runs (readScalarCode dst emit) s
      (Function.update (Function.update s Register.input rest) dst ((w.flatMap emit).reverse ++ s dst)) c := by
  have hv (src out : List Bool) : view s dst src out [] = Function.update (Function.update s Register.input src) dst out := by
    funext k; by_cases hk : k = Register.control <;> simp_all [view,Function.update, hc.symm]
  have hu : Function.update s Register.input (codeWord w ++ rest) = view s dst (codeWord w ++ rest) (s dst) [] := by
    rw [hv]
    have he : Function.update s Register.input (codeWord w ++ rest) dst = s dst := Function.update_of_ne hi ..
    rw [← he, Function.update_eq_self]
  have hr := loop_run s dst hi hc emit w rest (s dst)
  rw [hv] at hr
  have ht := Runs.push (view s dst (codeWord w ++ rest) (s dst) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst (codeWord w ++ rest) (s dst) [true]) _ at ht
  refine ⟨cost emit w+2,?_,?_⟩
  · exact cost_bound emit w
  · apply Runs.cases_true hsrc
    rw [hu]
    exact Runs.seq ht hr

/-- Uniform streaming reader for a scalar in the outer packet. -/
def scalarReader (emit : Emit) :
    Reader (fun n : ℕ => wire [n]) (fun n => n.bits.flatMap emit) ∅ where
  program := readScalarCode Register.output emit
  scale := max (emit false).length (emit true).length + 6
  runs n rest out ct _ := by
    let s := bank (wire [n] ++ rest) out ct
    obtain ⟨c,hc,hr⟩ := readScalarCode_runs s Register.output (by decide) (by decide) emit n.bits rest
      (by simp [s,bank]) rfl
    refine ⟨c,hc.trans (Nat.mul_le_mul_left _ ?_),?_⟩
    · simp [wire, CellMacro.Generator.records]
      nlinarith [Nat.zero_le (n.bits.length^2)]
    · convert hr using 1
      funext k; cases k <;> rfl

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadMany
section
/-! # Bounded counted-list traversal for the native packet decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

/-- A checked conversion of a binary length to unary loop tokens. Its clock is measured in
the number of declared members, each of which has a nonempty literal packet encoding. -/
structure CountRoutine (k : Fin 3) where
  /-- Program using the digit scratch stack and the designated list counter. -/
  program : Program Register
  /-- Absolute numerical clock multiplier. -/
  scale : ℕ
  /-- Conversion leaves every other counter and both public streams intact. -/
  runs (n : ℕ) (rest out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ scale*(n+1)^2, Runs program
      (Function.update (bank rest out ct) Register.digits n.bits.reverse)
      (bank rest out (Function.update ct k (List.replicate n true))) c

private theorem update_count (k : Fin 3) (s out : List Bool) (ct : Fin 3 → List Bool) (v : List Bool) :
    Function.update (bank s out ct) (Register.counter k) v = bank s out (Function.update ct k v) := by
  funext r
  cases r <;> simp [bank,Function.update]

private def visitsCost {α : Type} (src : α → List Bool) (C : ℕ) (xs : List α) :=
  (xs.map (fun a => C*((src a).length+1)^2+1)).sum

private theorem visitsCost_le {α : Type} (src : α → List Bool) (C : ℕ)
    (hp : ∀ a, 0 < (src a).length) (xs : List α) :
    visitsCost src C xs ≤ (4*C+1)*(xs.flatMap src).length^2 := by
  induction xs with
  | nil => simp [visitsCost]
  | cons a as ih =>
    have hl := hp a
    have hw : (src a).length+1 ≤ 2*(src a).length := by omega
    have he := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hw 2)
    have hu : 1 ≤ (src a).length^2 := Nat.one_le_pow _ _ hl
    simp only [visitsCost, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append] at ih ⊢
    nlinarith only [ih,he,hu,Nat.zero_le (C*(src a).length*(as.flatMap src).length),
      Nat.zero_le ((src a).length*(as.flatMap src).length)]

private theorem many_runs {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)} (k : Fin 3)
    (hk : k ∉ K) (p : Reader src dst K) (xs : List α) (rest out : List Bool)
    (ct : Fin 3 → List Bool) (hc : ∀ j ∈ K, ct j = []) (h0 : ct k = []) :
    ∃ c ≤ visitsCost src p.scale xs+1, Runs (.loop (.counter k) p.program p.program)
      (bank (xs.flatMap src ++ rest) out (Function.update ct k (List.replicate xs.length true)))
      (bank rest ((xs.flatMap dst).reverse ++ out) ct) c := by
  induction xs generalizing out with
  | nil =>
    have he : Function.update ct k [] = ct := by rw [← h0, Function.update_eq_self]
    simp only [List.length_nil, List.replicate_zero, he, List.flatMap_nil, List.nil_append,
      List.reverse_nil, visitsCost, List.map_nil, List.sum_nil, Nat.zero_add]
    exact ⟨1,le_rfl,Runs.loop_nil h0⟩
  | cons a as ih =>
    let ctx := Function.update ct k (List.replicate as.length true)
    obtain ⟨u,hu,run⟩ := p.runs a (as.flatMap src ++ rest) out ctx (fun j hj => by
      have he : j ≠ k := fun h => hk (h ▸ hj)
      simpa only [ctx,Function.update_of_ne he] using hc j hj)
    obtain ⟨v,hv,again⟩ := ih ((dst a).reverse ++ out)
    let start := bank (src a ++ (as.flatMap src ++ rest)) out
      (Function.update ct k (List.replicate (a::as).length true))
    have hs : start (.counter k) = true :: List.replicate as.length true := by simp [start,bank,List.replicate_succ]
    have hup : Function.update start (.counter k) (List.replicate as.length true) =
        bank (src a ++ (as.flatMap src ++ rest)) out ctx := by
      simp only [start,update_count,Function.update_idem,ctx]
    have hloop := Runs.loop_true (p := p.program) hs (hup.symm ▸ run) again
    refine ⟨v+u+1,?_,?_⟩
    · simp only [visitsCost, List.map_cons,List.sum_cons] at hv ⊢
      omega
    · simpa only [start,List.flatMap_cons,List.reverse_append,List.append_assoc] using hloop

/-- Execute the count header, fill a designated counter and visit each serialized member.
The child program sees the remaining count on its caller-owned stack. -/
def readMany {α : Type} {src dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : Reader src dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (src a).length) :
    Reader (fun xs : List α => wire [xs.length] ++ xs.flatMap src) (fun xs => xs.flatMap dst) (insert k K) where
  program := .seq (readScalarCode .digits (fun b => [b]))
    (.seq counter.program (.loop (.counter k) p.program p.program))
  scale := 8+counter.scale+(4*p.scale+1)
  runs xs rest out ct h := by
    let tail := xs.flatMap src ++ rest
    let s := bank (wire [xs.length] ++ tail) out ct
    have h0 := h k (Finset.mem_insert_self ..)
    obtain ⟨u,hu,word⟩ := readScalarCode_runs s .digits (by decide) (by decide) (fun b => [b])
      xs.length.bits tail (by simp [s,bank]) rfl
    have he : Function.update (Function.update s .input tail) .digits
        ((xs.length.bits.flatMap fun b => [b]).reverse ++ s .digits) =
        Function.update (bank tail out ct) .digits xs.length.bits.reverse := by
      funext r; cases r <;> simp [s,bank,Function.update]
    rw [he] at word
    obtain ⟨v,hv,tokens⟩ := counter.runs xs.length tail out ct h0
    obtain ⟨w,hw,body⟩ := many_runs k hk p xs rest out ct (fun j hj => h j (Finset.mem_insert_of_mem hj)) h0
    refine ⟨w+v+u,?_,?_⟩
    · have hvst := visitsCost_le src p.scale hp xs
      have hlen := length_le_flat src xs hp
      have hwl : xs.length.bits.length+1 ≤ (wire [xs.length]).length := by simp [wire,CellMacro.Generator.records]; omega
      let n := (wire [xs.length] ++ xs.flatMap src).length
      have hB : xs.length.bits.length+1 ≤ (n+1)^2 := by
        have hl : xs.length.bits.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
        nlinarith only [hl, Nat.zero_le n, Nat.zero_le (n^2)]
      have hN : xs.length+1 ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hT : (xs.flatMap src).length ≤ n+1 := by dsimp only [n]; rw [List.length_append]; omega
      have hV := Nat.mul_le_mul_left counter.scale (Nat.pow_le_pow_left hN 2)
      have hW := Nat.mul_le_mul_left (4*p.scale+1) (Nat.pow_le_pow_left hT 2)
      have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
      change _ ≤ (8+counter.scale+(4*p.scale+1))*(n+1)^2
      simp only [List.length_singleton, max_self] at hu
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · simpa only [s,tail,List.append_assoc] using Runs.seq word (Runs.seq tokens body)

/-- A typed prefix reader can operate under any fixed number of CQF quote layers. -/
abbrev TypedReader {α : Type} (raw : α → List ℕ) (dst : α → List Bool) (clean : Finset (Fin 3)) :=
  (emit : Emit) → Reader (fun a => wire (raw a)) (fun a => (dst a).flatMap emit) clean

/-- Relabel a typed input with pointwise-equal physical field sequences and output bits. -/
def typedOn {α β : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw dst K) (f : β → α) {src' : β → List ℕ} {dst' : β → List Bool}
    (hs : ∀ b, raw (f b) = src' b) (hd : ∀ b, dst (f b) = dst' b) : TypedReader src' dst' K :=
  fun emit => ((p emit).on f).castCode (fun b => congrArg wire (hs b)) (fun b => congrArg (List.flatMap emit) (hd b))

/-- Pairing two actual typed readers implements precisely the upstream first-component framing. -/
def typedPair {α β : Type} {raw : α → List ℕ} {dst : α → List Bool}
    {raw' : β → List ℕ} {dst' : β → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw dst K) (q : TypedReader raw' dst' L) :
    TypedReader (fun x : α × β => raw x.1 ++ raw' x.2) (prodCode dst dst') (K ∪ L) := by
  intro emit
  let pp := (p (underQuote emit)).on (Prod.fst : α × β → α)
  let qq := (q emit).on (Prod.snd : α × β → β)
  let endQuote : Reader (fun _ : α × β => []) (fun _ => emit false) K := (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K = K := Finset.union_self K
  let b := (pp.followed endQuote).followed qq
  exact (hK ▸ b).castCode (fun x => by simp)
    (fun x => by simp [prodCode,pairBits,flatMap_quote,List.append_assoc])

/-- A length-prefixed packet list becomes a CQF tagged list with a quoted frame for every
child payload and its own final false marker. -/
def typedList {α : Type} {raw : α → List ℕ} {dst : α → List Bool} {K : Finset (Fin 3)}
    (k : Fin 3) (counter : CountRoutine k) (p : TypedReader raw dst K)
    (hk : k ∉ K) (hp : ∀ a, 0 < (wire (raw a)).length) :
    TypedReader (fieldList raw) (listCode dst) (insert k K) := by
  intro emit
  let add (b : Bool) : Reader (fun _ : α => []) (fun _ => emit b) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  have hK : K ∪ K ∪ K = K := by simp
  let child := (add true).followed (p (underQuote emit)) |>.followed (add false)
  let core := readMany k counter (hK ▸ child) hk (fun a => by simpa using hp a)
  let done_ : Reader (fun _ : List α => []) (fun _ => emit false) (insert k K) :=
    (Reader.literal _).reserve (Finset.empty_subset _)
  let total := core.followed done_
  have hKK : insert k K ∪ insert k K = insert k K := Finset.union_self _
  apply (hKK ▸ total).castCode
  · intro xs
    have hw (as : List α) : wire (as.flatMap raw) = as.flatMap (fun a => wire (raw a)) := by
      induction as with | nil => rfl | cons a as ih => simp [ih]
    simp [fieldList,hw]
  · intro xs
    induction xs with
    | nil => simp [listCode]
    | cons a xs ih => simp [listCode,pairBits,flatMap_quote,List.append_assoc] at ih ⊢; exact ih

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketReadTags
section
/-! # Literal binary constructor-tag dispatch for the sparse packet reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private theorem headF (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs p (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (false :: src) out ct) s (c+1) := by
  apply Runs.cases_false (k := Register.input) (s := bank (false::src) out ct) (xs := src) rfl
  have he : Function.update (bank (false::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

private theorem headT (p q : Program Register) {src out : List Bool} {ct : Fin 3 → List Bool}
    {s : Store Register} {c : ℕ} (r : Runs q (bank src out ct) s c) :
    Runs (.cases .input .skip p q) (bank (true :: src) out ct) s (c+1) := by
  apply Runs.cases_true (k := Register.input) (s := bank (true::src) out ct) (xs := src) rfl
  have he : Function.update (bank (true::src) out ct) .input src = bank src out ct := by
    funext k; cases k <;> rfl
  exact he.symm ▸ r

/-- Literal trie for the marker, little-endian bits, and terminating marker of tags zero to three. -/
def tagDispatch (p : Fin 4 → Program Register) : Program Register :=
  let node (f t : Program Register) := Program.cases Register.input .skip f t
  let tt (r : Program Register) := node .skip (node .skip r)
  node .skip (node (node (node (tt (p 2)) .skip) (node (tt (p 3)) (p 1))) (p 0))

/-- Every tag consumes its entire serialized numeral and executes exactly its selected branch. -/
theorem tagDispatch_run (p : Fin 4 → Program Register) (i : Fin 4) (src out : List Bool)
    (ct : Fin 3 → List Bool) (s : Store Register) (c : ℕ) (r : Runs (p i) (bank src out ct) s c) :
    Runs (tagDispatch p) (bank (wire [i.val] ++ src) out ct) s (c+(wire [i.val]).length) := by
  fin_cases i
  · exact headT _ _ (headT _ _ r)
  · exact headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))
  · exact headT _ _ (headF _ _ (headF _ _ (headF _ _ (headT _ _ (headT _ _ r)))))
  · exact headT _ _ (headF _ _ (headT _ _ (headF _ _ (headT _ _ (headT _ _ r)))))

private theorem tag_cost (k : Fin 4) (n C c : ℕ) (hc : c ≤ C*(n+1)^2) :
    c+(wire [k.val]).length ≤ (C+1)*((wire [k.val]).length+n+1)^2 := by
  let t := (wire [k.val]).length
  have h₁ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (show n+1 ≤ t+n+1 by omega) 2)
  have h₂ : t ≤ (t+n+1)^2 := by nlinarith only [Nat.zero_le ((t+n)^2),Nat.zero_le t,Nat.zero_le n]
  change c+t ≤ (C+1)*(t+n+1)^2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Weaken a typed reader's clean-counter precondition for composition with other constructors. -/
def typedReserve {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K L : Finset (Fin 3)}
    (p : TypedReader raw enc K) (hk : K ⊆ L) : TypedReader raw enc L :=
  fun emit => (p emit).reserve hk

/-- Tagged sum of four literal packet payloads in the public constructor order. -/
def tagFields {α β γ δ : Type} (f : α → List ℕ) (g : β → List ℕ) (h : γ → List ℕ)
    (j : δ → List ℕ) : α ⊕ β ⊕ γ ⊕ δ → List ℕ :=
  Sum.elim (fun a => 0 :: f a) (Sum.elim (fun b => 1 :: g b) (Sum.elim (fun c => 2 :: h c) (fun d => 3 :: j d)))

private def withPrefix {α : Type} {raw : α → List ℕ} {enc : α → List Bool} {K : Finset (Fin 3)}
    (p : TypedReader raw enc K) (bs : List Bool) (emit : Emit) :
    Reader (fun x => wire (raw x)) (fun x => (bs ++ enc x).flatMap emit) K := by
  let lit : Reader (fun _ : α => []) (fun _ => bs.flatMap emit) K :=
    (Reader.literal _).reserve (Finset.empty_subset K)
  let r := lit.followed (p emit)
  exact ((Finset.union_self K) ▸ r).castCode (fun _ => rfl) (fun _ => List.flatMap_append.symm)

/-- A fixed bit-stack switch decodes all four constructor tags and emits their exact nested
sum prefixes under the caller's quote depth. -/
def typedTagged4 {α β γ δ : Type} {K : Finset (Fin 3)}
    {fa : α → List ℕ} {fb : β → List ℕ} {fc : γ → List ℕ} {fd : δ → List ℕ}
    {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool} {ed : δ → List Bool}
    (pa : TypedReader fa ea K) (pb : TypedReader fb eb K) (pc : TypedReader fc ec K) (pd : TypedReader fd ed K) :
    TypedReader (tagFields fa fb fc fd) (sumCode ea (sumCode eb (sumCode ec ed))) K := by
  intro emit
  let a := withPrefix pa [false] emit
  let b := withPrefix pb [true,false] emit
  let c := withPrefix pc [true,true,false] emit
  let d := withPrefix pd [true,true,true] emit
  let progs : Fin 4 → Program Register := ![a.program,b.program,c.program,d.program]
  let C := a.scale + b.scale + c.scale + d.scale
  refine ⟨tagDispatch progs,C+1,?_⟩
  intro x rest out ct hk
  have call {σ : Type} {raw : σ → List ℕ} {enc : σ → List Bool}
      (i : Fin 4) (p : Reader (fun x => wire (raw x)) enc K) (x : σ)
      (he : progs i = p.program) (hs : p.scale ≤ C) :
      ∃ u ≤ (C+1)*((wire (i.val::raw x)).length+1)^2,
        Runs (tagDispatch progs) (bank (wire (i.val::raw x) ++ rest) out ct)
          (bank rest ((enc x).reverse ++ out) ct) u := by
    obtain ⟨t,ht,hr⟩ := p.runs x rest out ct hk
    have hW : wire (i.val::raw x) = wire [i.val] ++ wire (raw x) := wire_append [i.val] _
    have hrun := tagDispatch_run progs i (wire (raw x) ++ rest) out ct _ t (he.symm ▸ hr)
    refine ⟨t+(wire [i.val]).length,?_,?_⟩
    · rw [hW,List.length_append]
      exact tag_cost i _ _ _ (ht.trans (Nat.mul_le_mul_right _ hs))
    · simpa only [hW,List.append_assoc] using hrun
  rcases x with x | (x | (x | x))
  · exact call 0 a x rfl (by dsimp only [C]; omega)
  · exact call 1 b x rfl (by dsimp only [C]; omega)
  · exact call 2 c x rfl (by dsimp only [C]; omega)
  · exact call 3 d x rfl (by dsimp only [C]; omega)

/-- Boolean table rows consume a literal zero or one numeral, and emit the actual Boolean bit. -/
def typedBoolean : TypedReader (fun b : Bool => [b.toNat]) Procedure.boolCode ∅ := by
  intro emit
  let f : Reader (fun _ : Unit => []) (fun _ => emit false) ∅ := Reader.literal _
  let t : Reader (fun _ : Unit => []) (fun _ => emit true) ∅ := Reader.literal _
  let ps : Fin 4 → Program Register := ![f.program,t.program,.skip,.skip]
  refine ⟨tagDispatch ps,f.scale+t.scale+7,?_⟩
  intro b rest out ct _
  cases b with
  | false =>
    obtain ⟨c,h,r⟩ := f.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 0 rest out ct _ c r
    refine ⟨c+2,?_,?_⟩
    · change c ≤ f.scale*(0+1)^2 at h
      change c+2 ≤ (f.scale+t.scale+7)*(2+1)^2
      omega
    · simpa [Procedure.boolCode] using run
  | true =>
    obtain ⟨c,h,r⟩ := t.runs () rest out ct (by simp)
    have run := tagDispatch_run ps 1 rest out ct _ c r
    refine ⟨c+4,?_,?_⟩
    · change c ≤ t.scale*(0+1)^2 at h
      change c+4 ≤ (f.scale+t.scale+7)*(4+1)^2
      omega
    · simpa [Procedure.boolCode] using run

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketBinaryCount
section
/-! # Reading a binary list length into a private unary counter

The input digits are most significant first. Each digit doubles the current
unary count with one scratch stack, then adds its low bit. The source, output
and the two other lexical counters stay available to the enclosing reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private def twice (k : Fin 3) : Program Register :=
  .seq (.push (.counter k) true) (.push (.counter k) true)

private def doubleBack (k : Fin 3) : Program Register :=
  .loop .scratch (twice k) (twice k)

private def digitStep (k : Fin 3) (b : Bool) : Program Register :=
  .seq (reverseMove (.counter k) .scratch)
    (.seq (doubleBack k) (if b then .push (.counter k) true else .skip))

/-- Consume the most-significant-first digit stack and build a unary count in slot `k`. -/
def countCode (k : Fin 3) : Program Register := .loop .digits (digitStep k false) (digitStep k true)

private def work (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) : Store Register
  | .digits => bits
  | .scratch => List.replicate t true
  | .counter i => if i = k then List.replicate n true else base (.counter i)
  | r => base r

private theorem write_count (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) (.counter k) (List.replicate m true) = work base k bits m t := by
  funext r
  cases r <;> simp [Function.update,work]
  rename_i i
  split <;> simp_all

private theorem write_scratch (base : Store Register) (k : Fin 3) (bits : List Bool) (n t m : ℕ) :
    Function.update (work base k bits n t) .scratch (List.replicate m true) = work base k bits n m := by
  funext r; cases r <;> simp [work, Function.update]

private theorem write_digits (base : Store Register) (k : Fin 3) (a b : List Bool) (n t : ℕ) :
    Function.update (work base k a n t) .digits b = work base k b n t := by
  funext r; cases r <;> simp [work, Function.update]

private theorem push_one (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (.push (.counter k) true) (work base k bits n t) (work base k bits (n+1) t) 1 := by
  have a := Runs.push (work base k bits n t) (.counter k) true
  have h : true :: work base k bits n t (.counter k) = List.replicate (n+1) true := by
    simp [work,List.replicate_succ]
  rw [h, write_count] at a
  exact a

private theorem doubleBack_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n t : ℕ) :
    Runs (doubleBack k) (work base k bits n t) (work base k bits (n+2*t) 0) (3*t+1) := by
  induction t generalizing n with
  | zero =>
    simpa only [doubleBack,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
      (Runs.loop_nil (k := Register.scratch) (p := twice k) (q := twice k) (s := work base k bits n 0) rfl)
  | succ t ih =>
    have h := (push_one base k bits n t).seq (push_one base k bits (n+1) t)
    have step : Runs (twice k)
        (Function.update (work base k bits n (t+1)) .scratch (List.replicate t true))
        (work base k bits (n+2) t) 2 := by rw [write_scratch]; exact h
    have loop := Runs.loop_true (p := twice k) (q := twice k)
      (show work base k bits n (t+1) .scratch = true :: List.replicate t true by simp [work,List.replicate_succ])
      step (ih (n+2))
    rw [show n+2*(t+1) = n+2+2*t by omega, show 3*(t+1)+1 = (3*t+1)+2+1 by omega]
    exact loop

private theorem digitStep_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) (b : Bool) :
    Runs (digitStep k b) (work base k bits n 0) (work base k bits (Nat.bit b n) 0) (5*n+3) := by
  have move := reverseMove_runs (Register.counter k) .scratch (by intro h; cases h) (work base k bits n 0)
  have src : work base k bits n 0 (.counter k) = List.replicate n true := by simp [work]
  rw [src, List.reverse_replicate, show work base k bits n 0 .scratch = [] from rfl, List.append_nil,
    show ([] : List Bool) = List.replicate 0 true from rfl, write_count, write_scratch, List.length_replicate] at move
  have back := doubleBack_runs base k bits 0 n
  rw [Nat.zero_add] at back
  cases b with
  | false =>
    have done := move.seq (back.seq (Runs.skip (work base k bits (2*n) 0)))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done
  | true =>
    have done := move.seq (back.seq (push_one base k bits (2*n) 0))
    rw [show 5*n+3 = (1+(3*n+1))+(2*n+1) by omega]
    exact done

private def value (n : ℕ) (bits : List Bool) : ℕ := bits.foldl (fun a b => Nat.bit b a) n

private theorem value_ge (n : ℕ) (bits : List Bool) : n ≤ value n bits := by
  induction bits generalizing n with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact (show n ≤ Nat.bit b n by cases b <;> simp [Nat.bit] <;> omega).trans (ih _)

private theorem count_runs (base : Store Register) (k : Fin 3) (bits : List Bool) (n : ℕ) :
    ∃ c ≤ (5*value n bits+4)*bits.length+1,
      Runs (countCode k) (work base k bits n 0) (work base k [] (value n bits) 0) c := by
  induction bits generalizing n with
  | nil => exact ⟨1,by simp,Runs.loop_nil rfl⟩
  | cons b bs ih =>
    let v := value (Nat.bit b n) bs
    obtain ⟨c,hc,tail⟩ := ih (Nat.bit b n)
    have step := digitStep_runs base k bs n b
    rw [← write_digits base k (b::bs) bs n 0] at step
    have hn := value_ge n (b::bs)
    change n ≤ v at hn
    refine ⟨c+(5*n+3)+1,?_,?_⟩
    · change c+(5*n+3)+1 ≤ (5*v+4)*(bs.length+1)+1
      change c ≤ (5*v+4)*bs.length+1 at hc
      rw [Nat.mul_add,Nat.mul_one]
      omega
    · cases b
      · exact Runs.loop_false rfl step tail
      · exact Runs.loop_true rfl step tail

private theorem value_bits (n : ℕ) : value 0 n.bits.reverse = n ∧ n.bits.length ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    simp only [value,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_cons]
    constructor
    · exact congrArg (Nat.bit b) ih.1
    · cases b <;> simp [Nat.bit] at hn ⊢ <;> omega

/-- The decoder runs on the actual bank and returns exactly one unary token
per list element, within the clock expected by the nested packet reader. -/
theorem countCode_runs (k : Fin 3) (n : ℕ) (src out : List Bool) (ct : Fin 3 → List Bool) (hc : ct k = []) :
    ∃ c ≤ 20*(n+1)^2, Runs (countCode k) (Function.update (bank src out ct) .digits n.bits.reverse)
      (bank src out (Function.update ct k (List.replicate n true))) c := by
  obtain ⟨a,ha,run⟩ := count_runs (bank src out ct) k n.bits.reverse 0
  obtain ⟨hv,hl⟩ := value_bits n
  rw [hv, List.length_reverse] at ha
  rw [hv] at run
  have initial : Function.update (bank src out ct) .digits n.bits.reverse =
      work (bank src out ct) k n.bits.reverse 0 0 := by
    funext r; cases r <;> simp [work, bank, Function.update]
    rintro rfl
    exact hc
  have final : work (bank src out ct) k [] n 0 = bank src out (Function.update ct k (List.replicate n true)) := by
    funext r; cases r <;> simp [work, bank, Function.update]
  refine ⟨a,?_,initial.symm ▸ final ▸ run⟩
  exact ha.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (5*n+4) hl) 1).trans (by nlinarith))

/-- The decoder supplies the count header for any of the three nesting levels. -/
def binaryCountRoutine (k : Fin 3) : CountRoutine k := ⟨countCode k,20,countCode_runs k⟩

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketTypedDecoder
section
/-! # Physical decoder from the team packet to the private compiler's typed input

Ports, routes, factor and record tags, tables and repeated directories are read in their
actual transport order. The three list-counter stacks are reused sequentially and never
alias a live outer list. Final reversal returns the canonical CQF tuple on one clean stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private abbrev natRaw (n : ℕ) : List ℕ := [n]

private def natR : TypedReader natRaw Nat.bits ∅ := scalarReader

private theorem wire_pos_cons (n : ℕ) (ns : List ℕ) : 0 < (wire (n::ns)).length := by simp

private def portR : TypedReader port Typed.port ∅ := by
  let p := typedPair natR (typedPair natR natR)
  exact typedReserve (typedOn p Typed.portFields (src' := port) (dst' := Typed.port)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private def routeR : TypedReader route Typed.route ∅ := by
  let p := typedPair natR (typedPair natR (typedPair portR portR))
  exact typedReserve (typedOn p Typed.routeFields (src' := route) (dst' := Typed.route)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private abbrev inner : Finset (Fin 3) := {2}
private abbrev mid : Finset (Fin 3) := {1,2}

private def vectorR : TypedReader vector Typed.naturals inner := by
  let p := typedList 2 (binaryCountRoutine 2) natR (by simp) (fun n => wire_pos_cons n [])
  exact typedOn p id (fun xs => by simp [fieldList,vector]) (fun _ => rfl)

private def boolVectorR : TypedReader (fun xs : List Bool => vector (xs.map Bool.toNat)) Typed.booleans inner := by
  let p := typedList 2 (binaryCountRoutine 2) typedBoolean (by simp) (fun b => wire_pos_cons _ [])
  exact typedOn p id (fun xs => by
    simp only [fieldList, vector, List.length_map, List.cons.injEq, true_and, id_eq]
    induction xs with | nil => rfl | cons b bs ih => simp [ih]) (fun _ => rfl)

private def factorR : TypedReader factor Typed.factor inner := by
  let a := typedReserve (typedPair vectorR boolVectorR) (L := inner) (by simp)
  let c := typedReserve (typedPair vectorR vectorR) (L := inner) (by simp)
  let d := typedReserve (typedPair natR portR) (L := inner) (by simp)
  exact typedOn (typedTagged4 a a c d) Typed.factorFields
    (fun f => by cases f <;> simp [Typed.factorFields,tagFields,factor,natRaw])
    (fun _ => rfl)

private def routesR : TypedReader (fieldList route) (listCode Typed.route) inner :=
  typedList 2 (binaryCountRoutine 2) routeR (by simp) (fun r => wire_pos_cons _ _)

private def recordR : TypedReader record Typed.record inner := by
  let a := typedReserve (typedPair natR (typedPair natR portR)) (L := inner) (by simp)
  let b := typedReserve (typedPair natR (typedPair natR (typedPair portR portR))) (L := inner) (by simp)
  let c := typedReserve (typedPair natR (typedPair natR (typedPair natR natR))) (L := inner) (by simp)
  let d := typedReserve (typedPair natR (typedPair portR (typedPair natR (typedPair vectorR routesR))))
    (L := inner) (by simp)
  exact typedOn (typedTagged4 a b c d) Typed.recordFields
    (fun r => by cases r <;> simp [Typed.recordFields,tagFields,record,natRaw,List.append_assoc])
    (fun _ => rfl)

private def boxR : TypedReader (fieldList factor) (listCode Typed.factor) mid :=
  typedList 1 (binaryCountRoutine 1) factorR (by decide) (fun f => by cases f <;> exact wire_pos_cons _ _)

private def boxesR : TypedReader (fieldList (fieldList factor)) (listCode (listCode Typed.factor)) {0,1,2} :=
  typedList 0 (binaryCountRoutine 0) boxR (by decide) (fun fs => wire_pos_cons _ _)

private def recordsR : TypedReader (fieldList record) (listCode Typed.record) mid :=
  typedList 1 (binaryCountRoutine 1) recordR (by decide) (fun r => by cases r <;> exact wire_pos_cons _ _)

private def reportsR : TypedReader (fieldList vector) (listCode Typed.naturals) mid :=
  typedList 1 (binaryCountRoutine 1) vectorR (by decide) (fun ws => wire_pos_cons _ _)

private def directoryFields (d : Directory) :=
  fieldList (fieldList factor) d.boxes ++ fieldList record d.records ++ fieldList vector d.reportedCounts

private def directoryR : TypedReader directoryFields Typed.directory Finset.univ := by
  let p := typedPair boxesR (typedPair recordsR reportsR)
  exact typedReserve (typedOn p (fun d : Directory => (d.boxes,d.records,d.reportedCounts))
    (src' := directoryFields) (dst' := Typed.directory) (fun _ => by simp [directoryFields,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

/-- The full packet is read in its literal word order. The output is the canonical typed pair
of private-wire count and directory; all temporary counters are clear after the last field. -/
def packetReader : TypedReader (fun x : ℕ × Directory => words x.2 x.1) Typed.input Finset.univ :=
  typedReserve (typedOn (typedPair natR directoryR) id (src' := fun x : ℕ × Directory => words x.2 x.1)
    (dst' := Typed.input) (fun x => by simp [directoryFields,words,natRaw,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

private def physicalReader : Reader (fun x : ℕ × Directory => bits x.2 x.1) Typed.input Finset.univ :=
  (packetReader (fun b => [b])).castCode (fun _ => rfl) (fun _ => by simp)

/-- Explicit quadratic-clock clean-stack decoder, using a single final output reversal. -/
noncomputable def decoder : Procedure (fun x : ℕ × Directory => bits x.2 x.1) Typed.input id where
  K := Register
  finiteK := inferInstance
  decideK := inferInstance
  input := .input
  output := .input
  program := .seq physicalReader.program (reverseMove .output .input)
  bound := Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2
  runs x := by
    let src := bits x.2 x.1
    let out := Typed.input x
    let ct : Fin 3 → List Bool := fun _ => []
    obtain ⟨c,hc,hr⟩ := physicalReader.runs x [] [] ct (fun _ _ => rfl)
    simp only [List.append_nil] at hr
    change Runs _ (bank src [] ct) (bank [] out.reverse ct) c at hr
    have hlen := hr.length_le .output
    change out.reverse.length ≤ 0+c at hlen
    simp only [List.length_reverse, Nat.zero_add] at hlen
    have hfinish := reverseMove_runs (Register.output) Register.input (by decide) (bank [] out.reverse ct)
    have h₀ : bank src [] ct = singletonStore Register.input src := by funext k; cases k <;> rfl
    have h₁ : Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
        (out.reverse.reverse ++ []) = singletonStore Register.input out := by
      rw [List.reverse_reverse,List.append_nil]
      funext k; cases k <;> rfl
    change Runs _ _ (Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
      (out.reverse.reverse ++ [])) (2*out.reverse.length+1) at hfinish
    rw [h₁,List.length_reverse] at hfinish
    rw [h₀] at hr
    refine ⟨2*out.length+1+c,?_,Runs.seq hr hfinish⟩
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ (3*physicalReader.scale+1)*(src.length+1)^2
    change c ≤ physicalReader.scale*(src.length+1)^2 at hc
    have hp := Nat.one_le_pow 2 (src.length+1) (by omega)
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega

/-- The native private parser has a quadratic time polynomial in the public packet length. -/
theorem decoder_quadratic : ∃ C : ℕ, ∀ n : ℕ, decoder.bound.eval n = C*(n+1)^2 := by
  refine ⟨3*physicalReader.scale+1, fun n => ?_⟩
  change (Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2).eval n = _
  simp

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLeafBit
section
/-! # Evaluating a parameter bit during private bytecode generation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

private abbrev BitInput (d : ℕ) := (Address.Layout d × Address.Layout d) × List ℕ

private def literalWord (d : ℕ) (s : BitInput d) : BitWord :=
  ⟨(Op.literal ((Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)))).bits⟩

private theorem literalWord_poly (d : ℕ) : Poly (literalWord d) := by
  have hv : Poly (fun s : BitInput d => Address.eval d (s.1.1,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.1,s.2)) by fun_prop)
  have hi : Poly (fun s : BitInput d => Address.eval d (s.1.2,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.2,s.2)) by fun_prop)
  apply (Poly.cond (testBit_poly.comp (hv.pair hi))
    (StackLanguage.Poly.const (BitWord.mk (Op.literal true).bits)) (StackLanguage.Poly.const (BitWord.mk (Op.literal false).bits))).of_eq
  intro s
  dsimp [literalWord]
  cases (Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)) <;> rfl

private noncomputable def bitProcedure (d : ℕ) :
    Procedure (pairCode Coding.code Coding.code) BitWord.val (literalWord d) :=
  (literalWord_poly d).some

/-- Evaluate both expressions, select the requested binary digit, and emit its literal instruction. -/
noncomputable def bitLeaf (d : ℕ) : Fragment IO :=
  (pairCall (bitProcedure d)).seq fixedLeaf

/-- A polynomial in the combined binary syntax and lexical environment bounds the entire
instruction emission, regardless of the magnitude of its evaluated bit index. -/
noncomputable def bitClock (d : ℕ) : TimeBound := pairClock (bitProcedure d) + 10

/-- The selected bit is written to the output as reversed bytecode. Both expressions see
the same lexical indices and the caller's earlier output is preserved as a suffix. -/
theorem bitLeaf_run (d : ℕ) (v i : NatExpr) (env : List ℕ) (out : List Bool)
    (hv : Address.depth v ≤ d) (hi : Address.depth i ≤ d) :
    ∃ t ≤ (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1),
      (bitLeaf d).Runs t (io (Coding.code (Address.pack d v,Address.pack d i)) (Coding.code env) out)
        (io [] (Coding.code env) ((Op.literal ((v.eval env).testBit (i.eval env))).bits.reverse ++ out)) := by
  obtain ⟨t,ht,hr⟩ := pairCall_run (bitProcedure d) (Address.pack d v,Address.pack d i) env out
  dsimp only [literalWord] at hr
  rw [Address.eval_pack v env hv, Address.eval_pack i env hi] at hr
  obtain ⟨u,hu,hs⟩ := fixedLeaf_run (Op.literal ((v.eval env).testBit (i.eval env))).bits (Coding.code env) out
  refine ⟨t+u, ?_, Fragment.runs_seq _ _ hr hs⟩
  simp only [bitClock, TimeBound.eval_add, TimeBound.eval_numeral]
  change u ≤ 4*2+2 at hu
  exact Nat.add_le_add ht hu

end CellMacro.Generator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLoopDispatch
section
/-! # The physical sparse repeat instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

private def limitPorts : IO → Ports
  | .row => .inr .limit
  | .env => .inl .env
  | .out => .inl .out

private theorem limitPorts_inj : Function.Injective limitPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [limitPorts]

/-- Loop payload stores one expression and just one body, irrespective of the bound. -/
def payload (expr body : List Bool) := codeWord expr ++ body

/-- Actual private repeat dispatcher, including expression evaluation, index update and
release of every retained input and work word. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO := Fragment.hide <|
  (Fragment.split (.inl .row) (.inr .limit)).seq <|
  (evaluator.mount limitPorts).seq <|
  (loopBound (.inr .limit) (.inr .remaining)).seq <|
  (Fragment.each (.inr .remaining) (iteration child)).seq <|
  (Fragment.erase (.inr .index)).seq (Fragment.erase (.inl .row))

private def baseFrame (body env out : List Bool) (i n : ℕ) : Frame :=
  {row := body,env := env,out := out,index := i.bits,remaining := List.replicate n true}

/-- Dynamic time of the repeat sweep with actual child costs; empty loops still check the
end marker. -/
def sweepCost (body env : List Bool) (cost : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (overhead body env i + cost i) + sweepCost body env cost (i+1) n

/-- Chronological concatenation over consecutive ordinal numbers. -/
def emittedRange (emit : ℕ → List Bool) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => emit i ++ emittedRange emit (i+1) n

/-- Starting at zero, the native ascending loop visits exactly the pure generator's
ordinal list. -/
theorem emittedRange_zero (emit : ℕ → List Bool) (n : ℕ) :
    emittedRange emit 0 n = (List.range n).flatMap emit := by
  have h (i n : ℕ) : emittedRange emit i n = (List.range' i n).flatMap emit := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [emittedRange, List.range'_succ, List.flatMap_cons, ih]
  rw [List.range_eq_range']; exact h 0 n

private theorem sweep_run (child : Fragment IO) (body env out : List Bool) (emit : ℕ → List Bool)
    (cost : ℕ → ℕ) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ sweepCost body env cost i n,
      (Fragment.each (.inr .remaining) (iteration child)).Runs t (baseFrame body env out i n).store
        (baseFrame body env ((emittedRange emit i n).reverse ++ out) (i+n) 0).store := by
  induction n generalizing i out with
  | zero =>
    exact ⟨1, le_rfl, Fragment.each_empty _ _ _ rfl⟩
  | succ n ih =>
    obtain ⟨d,hd,hc⟩ := h i le_rfl (by omega) out
    obtain ⟨u,hu,hr⟩ := iteration_run child body env out ((emit i).reverse ++ out) (List.replicate n true) i hc
    obtain ⟨v,hv,ht⟩ := ih ((emit i).reverse ++ out) (i+1) (fun j hj hj' => h j (by omega) (by omega))
    refine ⟨1+u+v, ?_, ?_⟩
    · rw [sweepCost]; omega
    · simp only [emittedRange, List.reverse_append, List.append_assoc, show i+(n+1) = i+1+n by omega]
      apply Fragment.each_cons (u := (baseFrame body env ((emit i).reverse ++ out) (i+1) n).store)
        (rest := List.replicate n true) (by simp [baseFrame,Frame.store,List.replicate_succ]) _ ht
      rw [Frame.update_store]
      exact hr

/-- Decoding and releasing the preserved body and bounds. -/
def overheadDispatch (expr body : List Bool) (n : ℕ) : ℕ :=
  2*(7*expr.length+10) + (7*n+8)*n.bits.length+3 + 2*(2*n.bits.length+1) + 2*(2*body.length+1)

/-- The actual repeat instruction emits the concatenated private bytecode for all copies.
Expression time and child time refer to checked executions of the installed fragments. -/
theorem dispatch_run (evaluator child : Fragment IO) (expr body env out : List Bool)
    (n : ℕ) (emit : ℕ → List Bool) (cost : ℕ → ℕ) {e : ℕ}
    (he : evaluator.Runs e (io expr env out) (io n.bits env out))
    (hc : ∀ j < n, ∀ acc, ∃ t ≤ cost j, child.Runs t
      (io body (codeWord j.bits ++ env) acc) (io [] (codeWord j.bits ++ env) ((emit j).reverse ++ acc))) :
    ∃ t ≤ overheadDispatch expr body n + e + sweepCost body env cost 0 n,
      (dispatch evaluator child).Runs t (io (payload expr body) env out)
        (io [] env (((List.range n).flatMap emit).reverse ++ out)) := by
  let f : Frame := {row := payload expr body,env := env,out := out}
  let f₁ : Frame := {f with row := body, limit := expr}
  let f₂ : Frame := {f₁ with limit := n.bits}
  let newOut := ((List.range n).flatMap emit).reverse ++ out
  let f₃ := baseFrame body env newOut n 0
  obtain ⟨a,ha,ra⟩ := Fragment.split_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .limit)
    (by simp) f.store expr body rfl rfl
  rw [Frame.update_store,Frame.update_store] at ra
  have rb : (evaluator.mount limitPorts).Runs e f₁.store f₂.store := by
    apply evaluator.runs_mount limitPorts_inj he
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · rintro (j|j) hj <;> cases j <;> first | rfl | exact (hj .row rfl).elim
  obtain ⟨b,hb,rc⟩ := loopBound_run (src := (Sum.inr Aux.limit : Ports)) (dst := .inr .remaining)
    (by simp) f₂.store n rfl rfl
  rw [Frame.update_store,Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := sweep_run child body env out emit cost 0 n (fun j _ hj => hc j (by omega))
  rw [emittedRange_zero, Nat.zero_add] at rd
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .index) f₃.store
  rw [Frame.update_store] at rg
  obtain ⟨k,hk,rk⟩ := Fragment.erase_run (.inl .row) (baseFrame body env newOut 0 0).store
  rw [Frame.update_store] at rk
  refine ⟨a+(e+(b+(d+(g+k)))), ?_, ?_⟩
  · change g ≤ 2*(2*n.bits.length+1) at hg
    change k ≤ 2*(2*body.length+1) at hk
    unfold overheadDispatch; omega
  · have hi : f.store = Sum.elim (io (payload expr body) env out) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    have ho : ((baseFrame body env newOut 0 0).set (.inl .row) []).store =
        Sum.elim (io [] env newOut) (fun _ => []) := by
      funext k; rcases k with k|k <;> cases k <;> rfl
    rw [hi] at ra
    rw [ho] at rk
    apply Fragment.runs_hide
    exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ rg rk))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCQFListMapCost
section
/-! # Actual cost of the private cell compiler's environment-indexed list maps

The program builds a quoted argument from the common environment, the current index, and
the selected list entry. Its child cost is charged only on that particular argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T : Type} (ea : A → List Bool) (eb : B → List Bool)

private abbrev mapEnvCode := prodCode ea (listCode eb)

private noncomputable abbrev mapIndex :=
  unaryToBits.comp (first unaryCode (mapEnvCode ea eb))

private noncomputable abbrev mapEnv := second unaryCode (mapEnvCode ea eb)

private noncomputable abbrev mapParam :=
  (first ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapList :=
  (second ea (listCode eb)).comp (mapEnv ea eb)

private noncomputable abbrev mapGet (d : B) :=
  (listGet eb d).comp ((mapIndex ea eb).pair (mapList ea eb))

private noncomputable abbrev mapArg (d : B) :=
  (mapParam ea eb).pair (mapGet ea eb d)

private noncomputable abbrev mapIdxArg (d : B) :=
  (mapParam ea eb).pair ((mapIndex ea eb).pair (mapGet ea eb d))

private noncomputable abbrev mapInput (d : B) :=
  ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb))).pair
    (identity (mapEnvCode ea eb))

private theorem map_arg_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B, ∀ i < x.2.length,
    (mapArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 ∧
    (mapIdxArg ea eb d).cost (i,x) ≤ K*((mapEnvCode ea eb x).length+1)^9 := by
  let U := unaryToBits.bound.eval 1
  let G := (listGet eb d).bound.eval 1
  let K := 10^32 * (U + 4^9 * G + 1)
  refine ⟨K,fun x i hi => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  let r := s^9
  have hs : 0 < s := Nat.zero_lt_succ _
  have sr : s ≤ r := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have s2 : s^2 ≤ r := Nat.pow_le_pow_right hs (by decide)
  have hbits : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code eb x.2
  have henv : (mapEnvCode ea eb x).length = 2*(ea x.1).length + (listCode eb x.2).length + 1 := by
    simp only [mapEnvCode,prodCode,pairBits_length]
  have hi1 : i+1 ≤ s := by dsimp [s]; omega
  have hl : (listCode eb x.2).length+1 ≤ s := by dsimp [s]; omega
  have ha : (ea x.1).length+1 ≤ s := by dsimp [s]; omega
  have ht : (prodCode unaryCode (mapEnvCode ea eb) (i,x)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    dsimp only [s] at hi1 ⊢
    omega
  have hb : (prodCode Nat.bits (listCode eb) (i,x.2)).length+1 ≤ 4*s := by
    simp only [prodCode,pairBits_length]; omega
  have hu := cost_unaryToBits i
  simp only [unaryCode,List.length_replicate] at hu
  have ui := hu.trans (Nat.mul_le_mul_left U ((Nat.pow_le_pow_left hi1 2).trans s2))
  have gi := (cost_listGet eb d (i,x.2)).trans
    (Nat.mul_le_mul_left G (Nat.pow_le_pow_left hb 9))
  rw [Nat.mul_pow] at gi
  have fi := cost_first unaryCode (mapEnvCode ea eb) (i,x)
  have ei := cost_second unaryCode (mapEnvCode ea eb) (i,x)
  have ax := cost_first ea (listCode eb) x
  have lx := cost_second ea (listCode eb) x
  have ci := cost_comp unaryToBits (first unaryCode (mapEnvCode ea eb)) (i,x)
  have ca := cost_comp (first ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cl := cost_comp (second ea (listCode eb)) (mapEnv ea eb) (i,x)
  have cp := cost_pair (mapIndex ea eb) (mapList ea eb) (i,x)
  have cg := cost_comp (listGet eb d) ((mapIndex ea eb).pair (mapList ea eb)) (i,x)
  have cp' := cost_pair (mapIndex ea eb) (mapGet ea eb d) (i,x)
  have b := cost_pair (mapParam ea eb) (mapGet ea eb d) (i,x)
  have bi := cost_pair (mapParam ea eb) ((mapIndex ea eb).pair (mapGet ea eb d)) (i,x)
  change unaryToBits.cost i ≤ U*r at ui
  change (listGet eb d).cost (i,x.2) ≤ G*(4^9*r) at gi
  change (mapEnv ea eb).cost (i,x) ≤ _ at ei
  rw [Nat.mul_left_comm G (4^9) r] at gi
  change (mapIndex ea eb).cost (i,x) ≤ unaryToBits.cost i+(4*(unaryCode i).length+2)+_ at ci
  change (mapParam ea eb).cost (i,x) ≤ (first ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at ca
  change (mapList ea eb).cost (i,x) ≤ (second ea (listCode eb)).cost x+
    (4*(mapEnvCode ea eb x).length+2)+_ at cl
  change (mapGet ea eb d).cost (i,x) ≤ (listGet eb d).cost (i,x.2)+
    (4*(prodCode Nat.bits (listCode eb) (i,x.2)).length+2)+_ at cg
  change (first ea (listCode eb)).cost x ≤ 16*s at ax
  change (second ea (listCode eb)).cost x ≤ 64*s at lx
  change (mapArg ea eb d).cost (i,x) ≤ _ at b
  change (mapIdxArg ea eb d).cost (i,x) ≤ _ at bi
  change (mapArg ea eb d).cost (i,x) ≤ K*r ∧ (mapIdxArg ea eb d).cost (i,x) ≤ K*r
  have hr : 1 ≤ r := hs.trans_le sr
  have henv' : (mapEnvCode ea eb x).length+1 = s := rfl
  simp only [unaryCode,List.length_replicate] at ci
  simp only [K,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  norm_num at gi ⊢
  omega

private theorem map_input_bounds (d : B) : ∃ K : ℕ, ∀ x : A × List B,
    (mapInput ea eb d).cost x ≤ K*((mapEnvCode ea eb x).length+1)^2 := by
  let U := (NativeAIG.Emission.listUnaryLength eb d).bound.eval 1
  refine ⟨10^12*(U+1),fun x => ?_⟩
  let s := (mapEnvCode ea eb x).length+1
  have hl : (listCode eb x.2).length+1 ≤ s := by simp only [s,mapEnvCode,prodCode,pairBits_length]; omega
  have su : s ≤ s^2 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 1 ≤ 2 by decide))
  have hu := (cost_listUnaryLength eb d x.2).trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left hl 2))
  have hp := cost_second ea (listCode eb) x
  have hc := cost_comp (NativeAIG.Emission.listUnaryLength eb d) (second ea (listCode eb)) x
  have hi := cost_identity (mapEnvCode ea eb) x
  have h := cost_pair ((NativeAIG.Emission.listUnaryLength eb d).comp (second ea (listCode eb)))
    (identity (mapEnvCode ea eb)) x
  change (mapInput ea eb d).cost x ≤ 10^9*(_+_+(mapEnvCode ea eb x).length+1) at h
  change (second ea (listCode eb)).cost x ≤ 64*s at hp
  change _ ≤ (NativeAIG.Emission.listUnaryLength eb d).cost x.2+(4*(listCode eb x.2).length+2)+_ at hc
  change (mapInput ea eb d).cost x ≤ 10^12*(U+1)*s^2
  have hs : 0 < s := Nat.zero_lt_succ _
  have hs' : (mapEnvCode ea eb x).length+1=s := rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  norm_num
  omega

/-- The tabulation wrapper charges the current argument preparation, the selected
child and the encoded table prefix. The constant depends only on the fixed
preparation code, result encoder and fallback value. -/
private theorem map_finish {D : Type} {ed : D → List Bool} {et : T → List Bool}
    {select : ℕ × (A × List B) → D} (arg : Procedure (prodCode unaryCode (mapEnvCode ea eb)) ed select)
    (d : B) (e : T) (H : ℕ)
    (hw : ∀ x : A × List B, ∀ i < x.2.length, (ed (select (i,x))).length ≤ 8*((mapEnvCode ea eb x).length+1))
    (hc : ∀ x : A × List B, ∀ i < x.2.length, arg.cost (i,x) ≤ H*((mapEnvCode ea eb x).length+1)^9) :
    ∃ K : ℕ, ∀ {f : D → T} (p : Procedure ed et f) (x : A × List B) {L C : ℕ},
    (∀ i < x.2.length, (et (f (select (i,x)))).length ≤ L) →
    (∀ i < x.2.length, p.cost (select (i,x)) ≤ C) →
    ((tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)).comp (mapInput ea eb d)).cost x ≤
      K*(x.2.length+1)*(C+((mapEnvCode ea eb x).length+1)^9+
        (tabSpan (mapEnvCode ea eb) x.2.length x L)^2+1) := by
  obtain ⟨I,hI⟩ := map_input_bounds ea eb d
  let M := 10^75*((listReverse et e).bound.eval 1+1)
  refine ⟨M*(H+35)+I+20,?_⟩
  intro f p x L C hL hC
  let s := (mapEnvCode ea eb x).length+1
  let n := x.2.length
  let span := tabSpan (mapEnvCode ea eb) n x L
  let V := C+s^9+span^2+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have hsr : s ≤ s^9 := by simpa only [pow_one] using (Nat.pow_le_pow_right hs (show 1 ≤ 9 by decide))
  have hs2 : s^2 ≤ s^9 := Nat.pow_le_pow_right hs (by decide)
  have hn : n ≤ s := by
    have := list_length_le_code eb x.2
    simp only [n,s,mapEnvCode,prodCode,pairBits_length]; omega
  have hword : (prodCode unaryCode (mapEnvCode ea eb) (n,x)).length ≤ 4*s := by
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate]
    simp only [s,mapEnvCode,prodCode,pairBits_length] at hn ⊢; omega
  have hstep (i : ℕ) (hi : i < n) : (p.comp arg).cost (i,x) ≤ (H+34)*s^9+C := by
    have hp := cost_comp p arg (i,x)
    have hw' := hw x i hi
    have hc' := hc x i hi
    have hv := hC i hi
    change (ed (select (i,x))).length ≤ 8*s at hw'
    change arg.cost (i,x) ≤ H*s^9 at hc'
    rw [Nat.add_mul]
    omega
  have htab := cost_tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg) n x hL hstep
  have hspan : (H+34)*s^9+C+span^2+1 ≤ (H+35)*V := by
    have hmono := Nat.mul_le_mul_left (H+34) (show s^9 ≤ V by dsimp [V]; omega)
    have hrest : C+span^2+1 ≤ V := by dsimp [V]; omega
    rw [show (H+35)*V=(H+34)*V+V by ring]
    omega
  have hb := htab.trans (Nat.mul_le_mul_left (M*(n+1)) hspan)
  let tab := tabulate (f:=fun x i => f (select (i,x))) e (p.comp arg)
  change tab.cost (n,x) ≤ M*(n+1)*((H+35)*V) at hb
  rw [show M*(n+1)*((H+35)*V)=(M*(H+35))*((n+1)*V) by ring] at hb
  have horig := cost_comp tab (mapInput ea eb d) x
  change (tab.comp (mapInput ea eb d)).cost x ≤ tab.cost (n,x)+
    (4*(prodCode unaryCode (mapEnvCode ea eb) (n,x)).length+2)+(mapInput ea eb d).cost x at horig
  have hVi : V ≤ (n+1)*V := by simpa using (Nat.mul_le_mul_right V (show 1 ≤ n+1 by omega))
  have hrV : s^9 ≤ V := by dsimp [V]; omega
  have him := (hI x).trans (Nat.mul_le_mul_left I ((hs2.trans hrV).trans hVi))
  change (tab.comp (mapInput ea eb d)).cost x ≤ (M*(H+35)+I+20)*(n+1)*V
  let Z := (n+1)*V
  rw [Nat.mul_assoc]
  change _ ≤ (M*(H+35)+I+20)*Z
  rw [Nat.add_mul (M*(H+35)+I) 20 Z, Nat.add_mul (M*(H+35)) I Z]
  change tab.cost (n,x) ≤ (M*(H+35))*Z at hb
  change (mapInput ea eb d).cost x ≤ I*Z at him
  change V ≤ Z at hVi
  omega

/-- Mapping a list with a common environment invokes the child once on each
actual list entry. A ninth power bounds indexed argument preparation, and a
quadratic term bounds manipulation of the partially constructed output table. -/
theorem cost_listMapWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → B → T} (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
      (x : A × List B) {L C : ℕ},
      (∀ b ∈ x.2, (et (f x.1 b)).length ≤ L) → (∀ b ∈ x.2, p.cost (x.1,b) ≤ C) →
      (listMapWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hmem (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d ∈ x.2 := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapArg ea eb d) d e H (by
    intro x i hi
    have := code_le_of_mem eb (hmem x i hi)
    change (prodCode ea eb (x.1,(x.2.drop i).headD d)).length ≤ _
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).1)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapWith
  rw [cost_congrFun]
  exact hK p x (fun i hi => hL _ (hmem x i hi)) (fun i hi => hC _ (hmem x i hi))

/-- The indexed list-map compiler passes the true binary position and the
corresponding encoded element to its child on each visited position. -/
theorem cost_listMapIdxWith (et : T → List Bool) (d : B) (e : T) :
    ∃ K : ℕ, ∀ {f : A → ℕ → B → T}
      (p : Procedure (prodCode ea (prodCode Nat.bits eb)) et (fun y => f y.1 y.2.1 y.2.2))
      (x : A × List B) {L C : ℕ},
      (∀ i : Fin x.2.length, (et (f x.1 i x.2[i])).length ≤ L) →
      (∀ i : Fin x.2.length, p.cost (x.1,i.val,x.2[i]) ≤ C) →
      (listMapIdxWith d e p).cost x ≤ K*(x.2.length+1)*
        (C+((prodCode ea (listCode eb) x).length+1)^9+
          (tabSpan (prodCode ea (listCode eb)) x.2.length x L)^2+1) := by
  obtain ⟨H,hH⟩ := map_arg_bounds ea eb d
  have hentry (x : A × List B) (i : ℕ) (hi : i < x.2.length) : (x.2.drop i).headD d = x.2[i] := by
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨K,hK⟩ := map_finish ea eb (et:=et) (mapIdxArg ea eb d) d e H (by
    intro x i hi
    have h := code_le_of_mem eb (List.getElem_mem hi)
    have hb : i.bits.length ≤ i := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hn := list_length_le_code eb x.2
    change (prodCode ea (prodCode Nat.bits eb) (x.1,i,(x.2.drop i).headD d)).length ≤ _
    rw [hentry x i hi]
    simp only [mapEnvCode,prodCode,pairBits_length]
    omega) (fun x i hi => (hH x i hi).2)
  refine ⟨K,?_⟩
  intro f p x L C hL hC
  unfold listMapIdxWith
  rw [cost_congrFun]
  apply hK p x
  · intro i hi
    change (et (f x.1 i ((x.2.drop i).headD d))).length ≤ L
    rw [hentry x i hi]
    exact hL ⟨i,hi⟩
  · intro i hi
    change p.cost (x.1,i,(x.2.drop i).headD d) ≤ _
    rw [hentry x i hi]
    exact hC ⟨i,hi⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_listMapWith
  cost_listMapIdxWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellEmitListCost
section
/-! # Native costs of compact record-list emitters

The original environment and list are retained through tabulation. Each actual
element is printed once, and the installed word concatenator sees the encoded
list of those emitted fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool}

private def mapWork (x : A) (rows : List B) (C L : ℕ) :=
  C+((prodCode ea (listCode eb) (x,rows)).length+1)^9+
    (tabSpan (prodCode ea (listCode eb)) rows.length (x,rows) L)^2+1

private theorem flatten_meter {xs : List (List Bool)} {N S L : ℕ}
    (hn : xs.length = N) (hL : ∀ w ∈ xs, w.length ≤ L)
    (hs : (N+1)*(L+1)+1 ≤ S) :
    listJoinWords.meter xs ≤ 16*(listJoinWords.bound.eval 1+1)*S^2 := by
  have h := listCode_length_map_bound (id : List Bool → List Bool) id xs L hL
  simp only [id_eq,List.map_id_fun,hn] at h
  have hnle : N*(L+1) ≤ (N+1)*(L+1) := Nat.mul_le_mul_right _ (Nat.le_succ N)
  rw [show 2*L+2=2*(L+1) by ring,Nat.mul_left_comm N 2] at h
  have sq := Nat.pow_le_pow_left (by omega : (listCode id xs).length+1 ≤ 3*S) 2
  rw [Nat.mul_pow] at sq
  have cost := (cost_listJoinWords xs).trans (Nat.mul_le_mul_left _ sq)
  have hflat := flatten_length_le_code xs
  have ssq : S ≤ S^2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 1 ≤ 2 by decide)
  simp only [meter,id_eq]
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  rw [show listJoinWords.bound.eval 1*(3^2*S^2) = 9*(listJoinWords.bound.eval 1*S^2) by ring] at cost
  omega

private theorem map_then_join {rows : A → List B} {words : A × List B → List (List Bool)}
    (hl : Procedure ea (listCode eb) rows) (p : Procedure (prodCode ea (listCode eb)) (listCode id) words)
    (x : A) {K C L : ℕ} (hnum : (words (x,rows x)).length = (rows x).length)
    (hout : ∀ w ∈ words (x,rows x), w.length ≤ L)
    (hcall : p.cost (x,rows x) ≤ K*((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) :
    (listJoinWords.comp (p.comp ((identity ea).pair hl))).meter x ≤
      (10^14*(K+1)*(listJoinWords.bound.eval 1+1))*
      (hl.meter x+((rows x).length+1)*(mapWork (ea := ea) (eb := eb) x (rows x) C L)) := by
  let env := (x,rows x)
  let N := (rows x).length
  let raw := (prodCode ea (listCode eb) env).length
  let S := tabSpan (prodCode ea (listCode eb)) N env L
  let V := mapWork (ea := ea) (eb := eb) x (rows x) C L
  let U := hl.meter x + (N+1)*V
  let J := listJoinWords.bound.eval 1+1
  let arg := (identity ea).pair hl
  let m := p.comp arg
  have hraw : raw+1 ≤ V := by
    have h : raw+1 ≤ (raw+1)^9 := Nat.le_self_pow (by decide) _
    change raw+1 ≤ C+(raw+1)^9+S^2+1
    omega
  have hsq : S^2 ≤ V := by change _ ≤ C+(raw+1)^9+S^2+1; omega
  have hnV : V ≤ (N+1)*V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : (N+1)*V ≤ U := by dsimp [U]; omega
  have harg : (ea x).length+1 ≤ raw+1 := by
    simp only [raw,env,prodCode,pairBits_length]; omega
  have hK : 0 < K+1 := Nat.succ_pos K
  have hJ : 0 < J := Nat.succ_pos _
  have hkU : U ≤ (K+1)*J*U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hJ)
  have hC : p.cost env ≤ (K+1)*J*U := by
    apply hcall.trans
    change K*(N+1)*V ≤ _
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul _ hu
    exact (Nat.le_succ K).trans (Nat.le_mul_of_pos_right _ hJ)
  have hlen := p.output_length_le_cost env
  have hp : p.meter env ≤ 4*((K+1)*J*U) := by
    change p.cost env+raw+(listCode id (words env)).length+1 ≤ _
    change _ ≤ raw+p.cost env at hlen
    omega
  have hs : (N+1)*(L+1)+1 ≤ S := by dsimp [S,tabSpan]; omega
  have hj := flatten_meter hnum hout hs
  change listJoinWords.meter (words env) ≤ 16*J*S^2 at hj
  have hjsq : J*S^2 ≤ (K+1)*J*U := by
    calc _ ≤ J*U := Nat.mul_le_mul_left _ (hsq.trans (hnV.trans hu))
         _ ≤ (K+1)*(J*U) := Nat.le_mul_of_pos_left _ hK
         _ = _ := (Nat.mul_assoc ..).symm
  have hid := meter_identity ea x
  have hi := meter_pair (identity ea) hl x
  have hm := meter_comp p arg x
  have hf := meter_comp listJoinWords m x
  change arg.meter x ≤ _ at hi
  change m.meter x ≤ 6*(arg.meter x+p.meter env) at hm
  change (listJoinWords.comp m).meter x ≤ 6*(m.meter x+listJoinWords.meter (words env)) at hf
  change (listJoinWords.comp m).meter x ≤ (10^14*(K+1)*J)*U
  have hhl : hl.meter x ≤ U := by dsimp [U]; omega
  rw [show (10^14*(K+1)*J)*U = 10^14*((K+1)*J*U) by ring]
  rw [Nat.mul_assoc] at hj
  omega

/-- True child bounds at the actual stored entries suffice for the nonindexed
record compiler. The list argument is evaluated once before mapping. -/
theorem meter_flatMapList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → B → List Bool}
      (hl : Procedure ea (listCode eb) rows) (hf : Procedure (prodCode ea eb) id (fun z => f z.1 z.2))
      (x : A) {L C : ℕ},
      (∀ b ∈ rows x, (f x b).length ≤ L) → (∀ b ∈ rows x, hf.cost (x,b) ≤ C) →
      (flatMapList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapWith d [] hf
  have h := hK hf (x,rows x) hL hC
  unfold flatMapList
  rw [meter_congrFun]
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_map ..) _ h
  intro w hw
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
  exact hL b hb

/-- The indexed compiler visits each stored record with its original ordinal.
Only the output length and clock at these specific child arguments are charged. -/
theorem meter_flatMapIdxList (ea : A → List Bool) (eb : B → List Bool) (d : B) :
    ∃ P : ℕ, ∀ {rows : A → List B} {f : A → ℕ → B → List Bool}
      (hl : Procedure ea (listCode eb) rows)
      (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun z => f z.1 z.2.1 z.2.2))
      (x : A) {L C : ℕ},
      (∀ i : Fin (rows x).length, (f x i (rows x)[i]).length ≤ L) →
      (∀ i : Fin (rows x).length, hf.cost (x,i.val,(rows x)[i]) ≤ C) →
      (flatMapIdxList d hl hf).meter x ≤ P*(hl.meter x+((rows x).length+1)*
        (C+((prodCode ea (listCode eb) (x,rows x)).length+1)^9+
        (tabSpan (prodCode ea (listCode eb)) (rows x).length (x,rows x) L)^2+1)) := by
  obtain ⟨K,hK⟩ := cost_listMapIdxWith ea eb (id : List Bool → List Bool) d []
  refine ⟨10^14*(K+1)*(listJoinWords.bound.eval 1+1),?_⟩
  intro rows f hl hf x L C hL hC
  let p := listMapIdxWith d [] hf
  have h := hK hf (x,rows x) hL hC
  apply map_then_join (K := K) (C := C) (L := L) hl p x (List.length_mapIdx ..) _ h
  intro w hw
  have e := List.mem_iff_getElem.mp hw
  obtain ⟨i,hi,rfl⟩ := e
  have ht : i < (rows x).length := by simpa using hi
  rw [List.getElem_mapIdx]
  exact hL ⟨i,ht⟩

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxMapMeter
section
/-! # Metering compact reference lookup on the true input and output table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B T I : Type} {ea : A → List Bool} {eb : B → List Bool}
variable {et : T → List Bool} {f : A → B → T}

/-- Mapping compact references costs at most one degree more than the indexed
lookup. The state that stores output prefixes is charged at their true word lengths. -/
theorem measured_listMapWith (d : B) (e : T)
    (p : Procedure (prodCode ea eb) et (fun y => f y.1 y.2))
    (arg : I → A × List B) (s : I → ℕ) {K H : ℕ}
    (hsize : ∀ i, (prodCode ea (listCode eb) (arg i)).length +
      (listCode et ((arg i).2.map (f (arg i).1))).length + 1 ≤ H*(s i+1))
    (hchild : ∀ i, ∀ b ∈ (arg i).2, p.cost ((arg i).1,b) ≤ K*(s i+1)^9) :
    Measured s 10 (listMapWith d e p) arg := by
  obtain ⟨Q,hQ⟩ := cost_listMapWith (ea:=ea) (eb:=eb) et d e
  let R := 3*(H+1)+(H+1)^2
  refine ⟨Q*(H+1)*(K+H^9+R^2+1)+H,fun i => ?_⟩
  let x := arg i
  let t := s i+1
  let a := (prodCode ea (listCode eb) x).length
  let z := (listCode et (x.2.map (f x.1))).length
  let n := x.2.length
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hs : a+z+1 ≤ H*t := hsize i
  have hn : n ≤ a := by
    have := list_length_le_code eb x.2
    simp only [n,a,prodCode,pairBits_length]
    omega
  have hz (b : B) (hb : b ∈ x.2) : (et (f x.1 b)).length ≤ z :=
    code_le_of_mem et (List.mem_map_of_mem hb)
  have hcost := hQ p x hz (hchild i)
  have hn' : n+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have hz' : z+1 ≤ (H+1)*t := by rw [Nat.add_mul,Nat.one_mul]; omega
  have h₁ : a+1 ≤ H*t := by omega
  have ha := Nat.pow_le_pow_left h₁ 9
  rw [Nat.mul_pow] at ha
  have h₂ : t ≤ t^2 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
  have h₃ : (H+1)*t ≤ (H+1)*t^2 := Nat.mul_le_mul_left _ h₂
  have hprod := Nat.mul_le_mul hn' hz'
  rw [show ((H+1)*t)*((H+1)*t)=(H+1)^2*t^2 by ring] at hprod
  have hspan : tabSpan (prodCode ea (listCode eb)) n x z ≤ R*t^2 := by
    change a+n+(n+1)*(z+1)+1 ≤ (3*(H+1)+(H+1)^2)*t^2
    rw [Nat.add_mul (3*(H+1)) ((H+1)^2),Nat.mul_assoc 3 (H+1)]
    have hR : H*t ≤ (H+1)*t := Nat.mul_le_mul_right t (by omega)
    omega
  have hsp := Nat.pow_le_pow_left hspan 2
  rw [Nat.mul_pow,← pow_mul] at hsp
  have h₄ : t^(2*2) ≤ t^9 := Nat.pow_le_pow_right ht (by decide)
  have hsp' := hsp.trans (Nat.mul_le_mul_left _ h₄)
  have ht' : 1 ≤ t^9 := Nat.one_le_pow _ _ ht
  have hv : K*t^9+(a+1)^9+(tabSpan (prodCode ea (listCode eb)) n x z)^2+1 ≤
      (K+H^9+R^2+1)*t^9 := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hfin := hcost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Q hn') hv)
  change _ ≤ Q*((H+1)*t)*((K+H^9+R^2+1)*t^9) at hfin
  rw [show Q*((H+1)*t)*((K+H^9+R^2+1)*t^9)=Q*(H+1)*(K+H^9+R^2+1)*t^10 by ring] at hfin
  change (listMapWith d e p).cost x+a+z+1 ≤ (Q*(H+1)*(K+H^9+R^2+1)+H)*t^10
  rw [Nat.add_mul]
  have ht₁ : t ≤ t^10 := by simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 10 by decide)
  have hw := hs.trans (Nat.mul_le_mul_left H ht₁)
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  measured_listMapWith)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI
end
