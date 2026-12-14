-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0287x1
import OAI.Fused.B0307x0
import OAI.Fused.B0284x0
import OAI.Fused.B0265
import OAI.Fused.B0208

-- SOURCE OAI.Computability.BorderVNP.CellPacketDelivered
section
/-! # Original-site bits in the cell initializer's physical RAM

A native local copy or checked remote transmission is the last writer of a designated
consumer slot. Protecting the literal source against earlier writes connects that
consumer to the prepared processor inputs. The transmitted strings are the actual
one-copy factor encodings, including the private length headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM
open BorderVNP.RoutingISA
open BorderVNP.RoutingISA.Transmission
open BorderVNP.Packing.Directory (Layout Row)

/-- A concrete scheduled transfer, with a protected literal source and a last writer
at the destination. A remote transfer also checks the two real relay endpoints. -/
inductive Receipt {w : ℕ} : TeamHistory w → TeamHistory w → ℕ → ℕ → Prop
  | localCopy (h : TeamHistory w) (i j dst : ℕ)
      (write : LastWrite h.rows h.team h.count i .dataHere j dst)
      (room : (h.rows i).source.val + j < 2^w)
      (protect : ∀ k ≤ i, (h.rows k).protectsCell h.team ((h.rows i).source.val+j)) :
      Receipt h h ((h.rows i).source.val+j) dst
  | relay (sender receiver : TeamHistory w) (i j dst : ℕ)
      (row : i < sender.count) (offset : j < (sender.rows i).width.val)
      (sending : (sender.rows i).selected sender.team = some (some .sendData))
      (received : LastWrite receiver.rows receiver.team receiver.count i .receiveB j dst)
      (wire : sender.before i ((sender.rows i).senderAddress sender.pub (sender.before i) j) =
        receiver.linkWord i .receiveB 9 j)
      (protect : ∀ k < i, (sender.rows k).protectsCell sender.team ((sender.rows i).source.val+j)) :
      Receipt sender receiver ((sender.rows i).source.val+j) dst

/-- The checked slot contains exactly the original source word for either delivery role. -/
theorem Receipt.read {w : ℕ} {sender receiver : TeamHistory w} {src dst : ℕ}
    (receipt : Receipt sender receiver src dst) : receiver.history.val.2.2 dst = sender.initial src := by
  cases receipt
  case localCopy =>
    rename_i i j room protect write
    rw [sender.local_data write,Fin.val_add,Fin.val_ofNat,
      Nat.mod_eq_of_lt (write.slot_lt.trans (sender.rows i).width.isLt),Nat.mod_eq_of_lt room]
    unfold bitMemory
    rw [rangeMemory_eq_of_outside]
    · apply tableMemory_protected
      exact fun k hk => protect k hk.le
    · intro d hd
      have fit := (protect i le_rfl .dataHere write.selected d hd).1
      have := write.slot_lt
      omega
    · intro d hd
      have out := (protect i le_rfl .dataHere write.selected d hd).2
      have := write.slot_lt
      omega
  case relay =>
    rename_i i j row offset sending protect wire received
    rw [sender.remote_data receiver row offset sending received wire]
    exact tableMemory_protected sender.rows sender.team sender.pub sender.initial sender.bits i _ protect

/-- Readback of every original site from the actual team histories. The directory uses
the common padded description width. Each original bit has its own physical source
row and arrives at the slot of its cell, including when a site straddles two tails. -/
theorem delivered_strings {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead strings t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    ∀ b : Fin d.description, readings (history (owner (pp j).1)).history.val.2.2
      (cellBase (pp j).1 + (pp j).2 + b.val) = (strings j b).toNat := by
  intro b
  obtain ⟨r,hr,e,he,team,cell,slot,source⟩ := d.private_source_word pp lp literalHead
    strings j b hp ht short fits L P hlit hproc guess mem loaded
    scratchI scratchH literals
  have route := (routes r hr team e he).read
  have right := congrFun (initial r.team) (r.sourceBase (L r.team)+e)
  have eqWord := route.trans (right.trans source)
  rw [cell,Nat.add_assoc,slot,← Nat.add_assoc] at eqWord
  have cap : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  change ((history _).history.val.2.2 _).val = _
  rw [eqWord,Fin.val_ofNat,Nat.mod_eq_of_lt]
  cases strings j b <;> simp_all

/-- Original factor bytes in the physically received single-box reservation. -/
theorem delivered_sites {w : ℕ} (hw : 0 < w) (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (width : ℕ) (fs : Fin d.entries → List Factor)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p = List.ofFn (fun i : Fin d.literal =>
      d.literalBit literalHead (fun j => siteString width (fs j)) t p.val i.val))
    (history : ℕ → TeamHistory w) (owner cellBase : ℕ → ℕ)
    (initial : ∀ t, (history t).initial = Pins.preparedMemory (L t) (guess t) (mem t) (L t).count)
    (routes : ∀ r ∈ d.directory pp lp, r.team < d.teams → ∀ e < r.width,
      Receipt (history r.team) (history (owner r.cell)) (r.sourceBase (L r.team)+e)
        (cellBase r.cell+r.slot+e)) (j : Fin d.entries) :
    Delivered (description := d.description) (readings (history (owner (pp j).1)).history.val.2.2)
      (cellBase (pp j).1 + (pp j).2) width (fs j) := by
  intro b _
  exact delivered_strings hw d pp lp literalHead (fun j => siteString width (fs j)) hp ht short fits
    L P hlit hproc guess mem loaded scratchI scratchH literals history owner cellBase initial routes j b

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSiteTail
section
/-! # Disjoint one-copy box and tally regions of the original private string

The tally row list starts at a fixed public offset after the entire box reservation.
The native opaque packet copier and the weighted-unary scan never share a source
bit, even as the true body length varies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

/-- The padded literal holds the box at the front and the separate unary-position
description at a fixed publicly known offset. -/
def siteWithTally {description : ℕ} (width capacity : ℕ) (fs : List Factor)
    (tally : List Bool) (b : Fin description) : Bool :=
  if b.val < width+capacity then siteString width fs b else (tally[b.val-(width+capacity)]?).getD false

/-- Receiving a site string with a tally section supplies the opaque chunk's exact
input precondition, as well as the real bit words for the separate tally reader. -/
theorem siteWithTally_read {description : ℕ} (mem : ℕ → ℕ) (slot width capacity : ℕ)
    (fs : List Factor) (tally : List Bool) (room : (boxBody fs).length ≤ capacity)
    (fits : width+capacity+tally.length ≤ description)
    (received : ∀ b : Fin description, mem (slot+b.val) = (siteWithTally width capacity fs tally b).toNat) :
    Delivered (description := description) mem slot width fs ∧
      ∀ i : Fin tally.length, mem (slot+(width+capacity)+i.val) = tally[i.val].toNat := by
  constructor
  · intro b hb
    have before : b.val < width+capacity := by simp only [siteData,List.length_append,List.length_ofFn] at hb; omega
    simpa [siteWithTally,before] using received b
  · intro i
    have h := received ⟨width+capacity+i.val,by have := i.isLt; omega⟩
    simp only [siteWithTally, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt,Option.getD_some] at h
    simpa only [Nat.add_assoc] using h

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySidecar
section
/-!
# Compact immutable metadata for the unary powers at an original site

The sidecar begins after the reserved one-copy box body. It lists only weighted
positions, in that box's fixed order. The relative report lane is local to the original
box, while the absolute address of each occurrence is assigned by the actual bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord DiagonalResidueRAM

/-- An original weighted position, with no field for a placement-dependent address. -/
structure Position where
  /-- Parameter number in the batch coefficient map. -/
  parameter : ℕ
  /-- Binary place of the corresponding unary power. -/
  place : ℕ
  /-- One-copy lane tied to the external use report by the cell's public equality record. -/
  stagedReportRel : ℕ
  deriving DecidableEq

/-- The three fixed-width metadata words for one original position. -/
def Position.fields (x : Position) : List ℕ := [x.parameter,x.place,x.stagedReportRel]

/-- The initial count is followed by the fixed three-word rows in source order. -/
def fields (ps : List Position) : List ℕ := ps.length :: ps.flatMap Position.fields

/-- Fixed-width least-significant-first words in the delivered string. -/
def words (H : ℕ) (ps : List Position) : List (List Bool) :=
  (fields ps).map fun k => wordBits (word H k)

/-- The literal sidecar that is placed after the common body reservation. -/
def bits (H : ℕ) (ps : List Position) : List Bool := (words H ps).flatten

/-- All fields fit in the declared site-word width. -/
def Fits (H : ℕ) (ps : List Position) : Prop := ∀ k∈fields ps, k<2^H

/-- Each stored metadata word decodes to exactly the original number. -/
theorem words_values (H : ℕ) (ps : List Position) (hf : Fits H ps) :
    (words H ps).map value = fields ps := by
  rw [words,List.map_map]
  apply List.map_congr_left (g := id) (l := fields ps) (by
    intro k hk
    simp [value_wordBits,word_val _ _ (hf k hk)]) |>.trans
  exact List.map_id _

theorem fields_length (ps : List Position) : (fields ps).length=1+3*ps.length := by
  have h : (ps.flatMap Position.fields).length=3*ps.length := by
    induction ps with
    | nil => rfl
    | cons x xs ih => simp [Position.fields,ih,Nat.mul_succ,Nat.add_comm]; omega
  simp [fields,h,Nat.add_comm]

/-- Exact delivery overhead for one site, including its empty-list encoding. -/
theorem bits_length (H : ℕ) (ps : List Position) : (bits H ps).length = H*(1+3*ps.length) := by
  simp [bits,words,List.length_flatten,List.map_map,Function.comp_def,List.map_const',
    fields_length,Nat.mul_comm]

/-- Reserving a common body capacity and a common bound on the number of marked
positions yields a finite fixed delivery width independent of the chosen profile. -/
theorem description_cap (H bodyCap maxMarked : ℕ) (body : List Bool) (ps : List Position)
    (hbody : body.length≤bodyCap) (hmarked : ps.length ≤ maxMarked) :
    H+body.length+(bits H ps).length ≤ H+bodyCap+H*(1+3*maxMarked) := by
  rw [bits_length]
  exact Nat.add_le_add (Nat.add_le_add_left hbody H) (Nat.mul_le_mul_left H (by omega))

private theorem bitsAt_of_values {w : ℕ} (m : Memory w) (p : ℕ) (xs : List Bool)
    (h : ∀ j, (hj : j<xs.length) → (m (p+j)).val=xs[j].toNat) : DiagonalTallyBits.BitsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih (p+1) ?_⟩
    · have hh := h 0 (by simp)
      rw [Nat.add_zero] at hh
      exact hh
    intro j hj
    have a := h j.succ (by simpa using hj)
    rw [List.getElem_cons_succ] at a
    simpa only [Nat.add_assoc,Nat.add_comm 1 j] using a

/-- Reading a flat bit string as an ordered list of fields loses neither addresses nor bits. -/
theorem wordsAt_of_flat {w : ℕ} (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ j, (hj : j<xs.flatten.length) → (m (p+j)).val=xs.flatten[j].toNat) :
    DiagonalTallyBits.WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.flatten_cons,List.length_append] at h
    refine ⟨bitsAt_of_values m p b ?_,ih (p+b.length) ?_⟩
    · intro j hj
      have hh := h j (by omega)
      simpa [List.getElem_append_left hj] using hh
    · intro j hj
      have hh := h (b.length+j) (by omega)
      simpa [List.getElem_append_right (by omega : b.length ≤ b.length+j),Nat.add_assoc] using hh

/-- The genuine delivered site string supplies exactly these field words at its
profile-independent offset, while retaining the opaque box's original bytes. -/
theorem delivered_words {description w : ℕ} (m : Memory w) (slot H capacity : ℕ)
    (fs : List CellSparse.Factor) (ps : List Position)
    (hbox : (CellSparse.Packet.Source.boxBody fs).length≤capacity)
    (hsize : H+capacity+(bits H ps).length≤description)
    (received : ∀ j : Fin description, (m (slot+j.val)).val=
      (CellSparse.Packet.Source.siteWithTally H capacity fs (bits H ps) j).toNat) :
    DiagonalTallyBits.WordsAt m (slot+H+capacity) (words H ps) := by
  have tail := (CellSparse.Packet.Source.siteWithTally_read (fun a => (m a).val) slot H capacity fs
    (bits H ps) hbox hsize received).2
  apply wordsAt_of_flat
  intro j hj
  simpa only [bits,Nat.add_assoc] using tail ⟨j,hj⟩

end TallySidecar

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
section
/-! # Native decoding of the delivered weighted-site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalResidueRAM DiagonalTallyBits

/-- The first field is the number of marked positions. The raw start, width, and
packed destination are passed by the bundle traversal in registers 16, 17 and 20. -/
def headerSetup : Code := .block [.copy 50 16,.constant 51 1,.copy 52 17,.copy 53 20,.constant 63 1]

/-- Compute the number of subsequent fields by reading the actual packed count. -/
def rowsSetup : Code := .block [.load 51 20,.constant 58 3,.binary .mul 51 51 58]

/-- Decode the count, then the indicated number of three-field rows. -/
def decode : Code := .block [headerSetup,pack,rowsSetup,pack]

/-- Decoding the literal string writes exactly the packed count and metadata fields.
Every other register below 40 is available to the surrounding bundle traversal. -/
theorem decode_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p d H : ℕ) (ps : List Position)
    (hp : (s 16).val=p) (hh : (s 17).val=H) (hd : (s 20).val=d)
    (hw : H ≤ w) (room : 3<2^w)
    (hfit : p+(1+3*ps.length)*H<2^w) (hdest : d+(1+3*ps.length)<2^w)
    (sep : p+(1+3*ps.length)*H ≤ d ∨ d+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps)) :
    ∃ es t, Runs pub mac decode s m es t (outputMemory m d (words H ps)) ∧
      traceCost es ≤ headerSetup.slots + DiagonalTallyBits.ticks 1 H + rowsSetup.slots + DiagonalTallyBits.ticks (3*ps.length) H ∧
      (∀ j : Reg, j.val<40 → t j=s j) ∧ (t 53).val=d+1+3*ps.length := by
  let head := wordBits (word H ps.length)
  let rest := (ps.flatMap Position.fields).map (fun k => wordBits (word H k))
  have hwords : words H ps=head::rest := rfl
  have hlen : rest.length=3*ps.length := by
    have e := fields_length ps
    simp only [fields,List.length_cons] at e
    simp only [rest,List.length_map]
    omega
  have headLen : head.length=H := by simp [head]
  have allLen : ∀ b∈rest,b.length=H := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    simp
  have headVal : value head=ps.length := by
    simp [head,value_wordBits,word_val H ps.length (valid ps.length (by simp [fields]))]
  rw [hwords] at raw ⊢
  have raw₁ : WordsAt m p [head] := ⟨raw.1,trivial⟩
  have raw₂ : WordsAt m (p+H) rest := headLen ▸ raw.2
  have space₁ : p+H<2^w := by simp only [Nat.add_mul,Nat.one_mul] at hfit; omega
  have hwpos : w≠0 := by rintro rfl; simp at room
  have lowScratch (j : Reg) (hj : j.val<40) : j∉scratch := by
    intro hin
    have lb : ∀ x∈scratch, 40 ≤ x.val := by decide
    have := lb j hin
    omega
  have safe : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [headerSetup,Code.block,Code.safeReadOnly,hwpos]
  obtain ⟨a,s₁,r₁,c₁,e₁⟩ := headerSetup.runReadOnly pub mac m s safe
  have state₁ : (s₁ 50).val=p ∧ (s₁ 53).val=d ∧ (s₁ 51).val=1 ∧
      (s₁ 52).val=H ∧ (s₁ 63).val=1 := by
    change readings s₁ 50=p ∧ readings s₁ 53=d ∧ readings s₁ 51=1 ∧
      readings s₁ 52=H ∧ readings s₁ 63=1
    rw [e₁]
    simp [headerSetup,Code.block,Code.evalNat,readings,Function.update,hp,hh,hd]
  obtain ⟨sp,sd,sc,sw,sone⟩ := state₁
  have sep₁ : p+H ≤ d ∨ d+1 ≤ p := by simp only [Nat.add_mul,Nat.one_mul] at sep; omega
  obtain ⟨b,s₂,r₂,cb,pr₂,sp₂,sd₂⟩ := pack_runs pub mac s₁ m [head] sp sd sc sw sone hw
    (by simpa using headLen) (by simpa using space₁) (by simp; omega) (by simpa using sep₁) raw₁
  let m₂ := outputMemory m d [head]
  have val₂ : (m₂ d).val=ps.length := by
    have e := outputMemory_word_val m d [head] 0 (by simp) (by simpa using headLen.trans_le hw)
    simpa [headVal] using e
  have below₁ (j : Reg) (hj : j.val<40) : s₁ j=s j := Fin.ext ((congrFun e₁ j).trans
    (headerSetup.evalNat_protected _ _ _ (show headerSetup.protects 40 = true by decide) _ hj))
  have below₂ (j : Reg) (hj : j.val<40) : s₂ j=s j := (pr₂ j (lowScratch j hj)).trans (below₁ j hj)
  have d₂ : (s₂ 20).val=d := (congrArg Fin.val (below₂ 20 (by decide))).trans hd
  have safe₂ : rowsSetup.safeReadOnly w (readings pub) (readings m₂) (readings s₂) := by
    simp [rowsSetup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,readings,
      addressOpFits,d₂,val₂]
    omega
  obtain ⟨c,s₃,r₃,c₃,e₃⟩ := rowsSetup.runReadOnly pub mac m₂ s₂ safe₂
  have state₃ : (s₃ 50).val=p+H ∧ (s₃ 53).val=d+1 ∧ (s₃ 51).val=rest.length ∧
      (s₃ 52).val=H ∧ (s₃ 63).val=1 := by
    have sw₂ := (congrArg Fin.val (pr₂ 52 (by decide))).trans sw
    have one₂ := (congrArg Fin.val (pr₂ 63 (by decide))).trans sone
    change readings s₃ 50=p+H ∧ readings s₃ 53=d+1 ∧ readings s₃ 51=rest.length ∧
      readings s₃ 52=H ∧ readings s₃ 63=1
    rw [e₃]
    simp [rowsSetup,Code.block,Code.evalNat,Function.update,readings,addressOp,d₂,val₂,hlen,
      sw₂,one₂, Nat.mul_comm] at ⊢
    simpa using And.intro sp₂ sd₂
  have sep₂ : p+H+rest.length*H ≤ d+1 ∨ d+1+rest.length ≤ p+H := by
    rw [hlen]
    simp only [Nat.add_mul,Nat.one_mul] at sep
    omega
  have raw' : WordsAt m₂ (p+H) rest := words_congr m m₂ (p+H) H rest raw₂ allLen (by
    intro j hj hlo
    apply outputMemory_outside
    rw [hlen] at hlo
    simp only [Nat.add_mul,Nat.one_mul] at sep
    simp; omega)
  obtain ⟨sp₃,sd₃,sc₃,sw₃,one₃⟩ := state₃
  obtain ⟨e,t,r₄,ce,pr₄,_,dt⟩ := pack_runs pub mac s₃ m₂ rest sp₃ sd₃ sc₃ sw₃ one₃ hw allLen
    (by rw [hlen]; simpa [Nat.add_mul,Nat.add_assoc] using hfit)
    (by rw [hlen]; omega) sep₂ raw'
  have run := r₁.seq (r₂.seq (r₃.seq r₄))
  refine ⟨_,t,run,?_,?_,by simpa only [hlen] using dt⟩
  · have cb' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₂).trans cb.1
    have ce' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₄).trans ce.1
    simp only [List.length_singleton,hlen] at cb' ce'
    unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+traceCost e)) ≤ _
    omega
  · intro j hj
    have outside := lowScratch j hj
    exact (pr₄ j outside).trans ((Fin.ext ((congrFun e₃ j).trans
      (rowsSetup.evalNat_protected _ _ _ (show rowsSetup.protects 40=true by decide) _ hj))).trans (below₂ j hj))

end TallySidecar

end BorderVNP
end Computability
end OAI
end
