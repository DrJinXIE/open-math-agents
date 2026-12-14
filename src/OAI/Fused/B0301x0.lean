-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0287x0
import OAI.Fused.B0284x0
import OAI.Fused.B0107x1
import OAI.Fused.B0269x1
import OAI.Fused.B0261x6
import OAI.Fused.B0251x0

-- SOURCE OAI.Computability.BorderVNP.TransmissionLastWriteLayout
section
/-! # Last writers from disjoint allocated destination intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open private dest_ne_cursor from OAI.Fused.B0248x2

variable {w : ℕ}

private theorem writes_iff_mem (mode : Role) (s : Bank w) (a : ℕ) :
    mode.writes s a ↔ ∃ d ∈ mode.destinations, a = (s d + s 16).val := by
  cases mode <;> simp [Role.writes,Role.destinations,or_and_right,exists_or]

/-- For a fitted slot, the actual write set is the list of selected destination bases
translated by the ordinary natural offset. -/
theorem Role.writes_bitBank_iff (mode : Role) (r : Range w) (team : Word w) {k a : ℕ}
    (hk : k < r.width.val)
    (fit : ∀ d ∈ mode.destinations, (r.bank team d).val + r.width.val ≤ 2^w) :
    mode.writes (r.bitBank team k) a ↔ ∃ d ∈ mode.destinations, a = (r.bank team d).val + k := by
  rw [writes_iff_mem]
  have addr (d : Reg) (hd : d ∈ mode.destinations) :
      (r.bitBank team k d + r.bitBank team k 16).val = (r.bank team d).val + k := by
    have room := fit d hd
    simp only [Range.bitBank,Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
      Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (hk.trans r.width.isLt),Nat.mod_eq_of_lt (by omega :
        (r.bank team d).val + k < 2^w)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd).symm⟩⟩

/-- An allocated read-only cell is absent from every selected in-range bit handler's
physical write set. -/
theorem Range.protectsCell.not_writes {r : Range w} {team : Word w} {a k : ℕ}
    (protect : r.protectsCell team a) {mode : Role} (sel : r.selected team = some (some mode))
    (hk : k < r.width.val) : ¬mode.writes (r.bitBank team k) a := by
  rw [mode.writes_bitBank_iff r team hk (fun d hd => (protect mode sel d hd).1)]
  rintro ⟨d,hd,h⟩
  have := (protect mode sel d hd).2
  omega

/-- Natural interval layout certifies the last writer of a consumer slot. A co-located
wire may use exactly the same base for its two destinations. Every other destination in
the row must be disjoint from the nominated span, and subsequent rows must protect the slot. -/
theorem LastWrite.of_intervals {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (row_lt : i < count) (slot_lt : j < (rows i).width.val)
    (sel : (rows i).selected team = some (some mode)) (d : Reg) (hd : d ∈ mode.destinations)
    (address : a = ((rows i).bank team d).val + j)
    (fit : ∀ e ∈ mode.destinations, ((rows i).bank team e).val + (rows i).width.val ≤ 2^w)
    (apart : ∀ e ∈ mode.destinations,
      ((rows i).bank team e).val = ((rows i).bank team d).val ∨
      ((rows i).bank team e).val + (rows i).width.val ≤ ((rows i).bank team d).val ∨
      ((rows i).bank team d).val + (rows i).width.val ≤ ((rows i).bank team e).val)
    (later : ∀ n, i < n → n < count → (rows n).protectsCell team a) :
    LastWrite rows team count i mode j a := by
  refine ⟨row_lt,slot_lt,sel,(mode.writes_bitBank_iff (rows i) team slot_lt fit).mpr ⟨d,hd,address⟩,?_,?_⟩
  · intro k hjk hk
    rw [mode.writes_bitBank_iff (rows i) team hk fit]
    rintro ⟨e,he,ha⟩
    have := apart e he
    omega
  · intro n hin hn next hnext k hk
    exact (later n hin hn).not_writes hnext hk

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataLastWrite
section
/-! # Last writers of the actual placed data inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- On the receiver, a data row selects either a local copy or a physical read
from team A. A data row never writes its nominal A destination. -/
theorem Range.receivingData (r : Range w) (hw : 0 < w) (tag : r.kind = 1) :
    r.selected r.teamB = some (some (if r.teamA = r.teamB then .dataHere else .receiveB)) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  by_cases here : r.teamA = r.teamB <;>
    simp [Range.selected,Range.bank,decision,Decision.role,tag,one,here,Ne.symm]

private theorem data_dest {r : Range w} {team : Word w} (hw : 0 < w) (tag : r.kind = 1)
    {mode : Role} (sel : r.selected team = some (some mode)) {reg : Reg}
    (dst : reg ∈ mode.destinations) : reg = 14 := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag] at sel
  split_ifs at sel <;> cases sel <;> simp_all [Role.destinations]

/-- The four transfer columns that concern a data destination. These are read from
the scheduler image by `DataWriter.range_fields`; the source columns locate
the source team and its prepared data. -/
structure DataColumns (rows : ℕ → Range w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → ℕ) (origin stride : ℕ) : Prop where
  /-- All entries of the data prefix have tag one. -/
  kind : ∀ i : Fin (d.directory pp lp).length, (rows i).kind = 1
  /-- Destination team is the owner of the actual cell. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamB.val = owner (d.directory pp lp)[i.val].cell
  /-- Length of the exact populated delivery piece. -/
  width : ∀ i : Fin (d.directory pp lp).length, (rows i).width.val = (d.directory pp lp)[i.val].width
  /-- Receiver location is its physical bank base plus the within-cell slot. -/
  destination : ∀ i : Fin (d.directory pp lp).length,
    (rows i).dstB.val = origin+(d.directory pp lp)[i.val].cell*stride+(d.directory pp lp)[i.val].slot

/-- In the completed data-plus-shared directory, each bit of a genuine populated
data demand is the last writer of its assigned cell input. Compaction retains the
candidate, the two slicing schemes distinguish logical lanes, and the supplied-word
allocation gives distinct absolute addresses even for two ranges on the same team. -/
theorem data_lastWrite_disjoint {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        (origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∨
         ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ origin) ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let team := (rows i).teamB
  let mode : Role := if (rows i).teamA = team then .dataHere else .receiveB
  let a := d.deliveredAt pp lp origin stride ⟨i,j⟩
  have addr (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      d.deliveredAt pp lp origin stride ⟨n,k⟩ = (rows n).dstB.val+k.val :=
    congrArg (· + k.val) (cols.destination n).symm
  have input_lt (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      (rows n).dstB.val+k.val < origin+cells*stride := addr n k ▸ place.deliveredAt_lt bound origin stride room ⟨n,k⟩
  have positive (n : Fin (d.directory pp lp).length) : 0 < (d.directory pp lp)[n.val].width := by
    have mem := List.getElem_mem n.isLt
    exact of_decide_eq_true (List.mem_filter.mp (show (d.directory pp lp)[n.val] ∈ d.directory pp lp from mem)).2
  have fit (n : Fin (d.directory pp lp).length) :
      (rows n).dstB.val+(rows n).width.val ≤ 2^w := by
    let k : Fin (d.directory pp lp)[n.val].width := ⟨_,Nat.sub_lt (positive n) (by decide : 0 < 1)⟩
    have h := (input_lt n k).trans_le fits
    dsimp [k] at h
    rw [cols.width]; omega
  have selected : (rows i).selected team = some (some mode) := (rows i).receivingData hw (cols.kind i)
  apply LastWrite.of_intervals (i.isLt.trans_le enough) (show j.val < (rows i).width.val by rw [cols.width]; exact j.isLt)
    selected 14 (by dsimp [mode]; split <;> decide) (addr i j)
  · intro e he; rw [data_dest hw (cols.kind i) selected he]; exact fit i
  · intro e he; exact Or.inl (congrArg (fun x => ((rows i).bank team x).val) (data_dest hw (cols.kind i) selected he))
  · intro n hin hn m hm reg hr
    by_cases raw : n < (d.directory pp lp).length
    · let p : Fin (d.directory pp lp).length := ⟨n,raw⟩
      have hreg : reg = 14 := data_dest hw (cols.kind p) hm hr
      subst reg
      refine ⟨fit p,?_⟩
      change a < (rows p).dstB.val ∨ (rows p).dstB.val+(rows p).width.val ≤ a
      by_contra! clash
      let k : Fin (d.directory pp lp)[p.val].width := ⟨a-(rows p).dstB.val,by rw [← cols.width p]; omega⟩
      have he : d.deliveredAt pp lp origin stride ⟨i,j⟩ = d.deliveredAt pp lp origin stride ⟨p,k⟩ := by
        rw [addr p k]; change a = (rows p).dstB.val+(a-(rows p).dstB.val); omega
      have same := congrArg (fun b : d.PopulatedBit pp lp => b.1.val) (place.deliveredAt_injective bound origin stride room he)
      exact (Nat.ne_of_lt hin) same
    · obtain ⟨start,cap⟩ := shared n (by omega) hn m hm reg hr
      refine ⟨cap,start.elim (fun lo => Or.inl ((place.deliveredAt_lt bound origin stride room ⟨i,j⟩).trans_le lo)) ?_⟩
      intro hi
      have lo : origin ≤ a := by
        change origin ≤ origin + _ + _ + _
        omega
      exact Or.inr (hi.trans lo)

/-- The data-first specialization places every later writable range above the data slabs. -/
theorem data_lastWrite {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint place bound origin stride room hw fits cols count enough i j
  intro k hk hc m hm r hr
  obtain ⟨lo,fit⟩ := shared k hk hc m hm r hr
  exact ⟨Or.inl lo,fit⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSharedLastWrite
section
/-! # Last writes to the two ordered banks of each shared symbol pair -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM
open private square_key from OAI.Fused.B0261x6
open private addFieldVal cursorVal from OAI.Fused.B0269x1

variable {w : ℕ}

/-- The physical ranges carry the shared writer's ordered endpoint banks, with each
declared shared width bounded by their common stride. -/
structure Layout.LastWriteFields (l : Layout) (rows : ℕ → Range w) : Prop where
  /-- First endpoint of the original pair. -/
  first : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstA.val = l.view s t
  /-- Second endpoint in the reverse bank. -/
  second : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstB.val = l.view t s
  /-- The stride covers the complete shared payload, including selectors. -/
  width : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).width.val ≤ l.stride

/-- All shared descriptor columns survive the scheduler. This applies directly to
the emitted record words after the count update and also to the image before it. -/
theorem Layout.shared_range_fields (l : Layout) {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j)
    {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    let r := tableRange tab m (l.rowIndex s t)
    r.kind.val = 0 ∧ r.teamA.val = src (l.owners+s) ∧ r.teamB.val = src (l.owners+t) ∧
      r.width.val = l.selectors+l.crossWidth src s t ∧ r.source.val = 0 ∧
      r.dstA.val = l.view s t ∧ r.dstB.val = l.view t s := by
  let i := l.rowIndex s t
  have hi : i < tab.count := count ▸ l.index_lt hs ht
  let base := cursorAt (Fin.ofNat _ tab.records : Word w) 7 i
  have cap := al.address (tab.contains_record hi (by decide : 6 < 7))
  have bv : base.val = tab.records+i*7 := cursorVal tab.records 7 i (by omega)
  have column (j : Fin 7) : readings m (base + Fin.ofNat _ j.val).val = l.row src s t j := by
    have inside := tab.contains_record hi j.isLt
    rw [addFieldVal _ _ (by have := j.isLt; omega), bv,
      show tab.records+i*7+j.val = 7*i+tab.records+j.val by omega,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside)]
    simpa only [Layout.address,← recordBase,Nat.add_comm (7*i) tab.records] using records t ht s hs j
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings m base.val = 0
  simpa [Layout.row] using column 0

/-- The actual scheduler image and the shared emitter's exact seven-word rows supply
all fields needed for last-writer reconstruction. -/
theorem Layout.LastWriteFields.of_scheduled {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (fit : l.Fits w src) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j) :
    l.LastWriteFields (tableRange tab m) := by
  have cols t ht s hs := l.shared_range_fields image al recordBase count records (s := s) (t := t) hs ht
  exact ⟨fun t ht s hs => (cols t ht s hs).2.2.2.2.2.1,
    fun t ht s hs => (cols t ht s hs).2.2.2.2.2.2,
    fun t ht s hs => (cols t ht s hs).2.2.2.1 ▸ fit.widthFit t ht s hs⟩

/-- The shared pass's completed image supplies all recorded columns for the scheduler. -/
theorem Layout.LastWriteFields.of_image {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (shared : l.Image src (l.dataCount+l.groups.choose 2) before)
    (image : tab.Image row before (readings m)) (al : tab.Allocated w) (fit : l.Fits w src)
    (recordBase : tab.records = l.records) (count : tab.count = l.dataCount+l.groups.choose 2) :
    l.LastWriteFields (tableRange tab m) :=
  of_scheduled image al fit recordBase count (fun t ht s hs => shared.rows t ht s hs (l.index_lt hs ht))

private theorem index_covered (l : Layout) {i : ℕ} (hi : l.dataCount ≤ i)
    (endAt : i < l.dataCount+l.groups.choose 2) : ∃ t < l.groups, ∃ s < t, i = l.rowIndex s t := by
  have find (n : ℕ) (lt : i < l.dataCount+n.choose 2) : ∃ t < n, ∃ s < t, i = l.rowIndex s t := by
    induction n with
    | zero => simp at lt; omega
    | succ n ih =>
      by_cases prior : i < l.dataCount+n.choose 2
      · obtain ⟨t,ht,s,hs,eq⟩ := ih prior
        exact ⟨t,ht.trans n.lt_succ_self,s,hs,eq⟩
      · rw [choose_succ_two] at lt
        exact ⟨n,n.lt_succ_self,i-(l.dataCount+n.choose 2),by omega,by dsimp [Layout.rowIndex]; omega⟩
  exact find l.groups endAt

private theorem key_inj {g u v x y : ℕ} (hv : v < g) (hy : y < g) (eq : u*g+v = x*g+y) :
    u = x ∧ v = y := by
  have hdiv := congrArg (· / g) eq
  rw [Nat.mul_comm u g,Nat.mul_comm x g] at hdiv
  have hmod := congrArg (· % g) eq
  have hg : 0 < g := Nat.zero_lt_of_lt hv
  simpa only [Nat.mul_add_div hg, Nat.div_eq_of_lt hv,Nat.div_eq_of_lt hy,Nat.add_zero,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy] using And.intro hdiv hmod

private theorem destination_key {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (team : Word w) {s t : ℕ} (hs : s < t) (ht : t < l.groups) {mode : Role} {d : Reg}
    (hd : d ∈ mode.destinations) : ∃ k < l.groups^2,
    ((rows (l.rowIndex s t)).bank team d).val = l.banks+l.stride*k ∧
      (k = s*l.groups+t ∨ k = t*l.groups+s) := by
  have cases : d = 13 ∨ d = 14 := by cases mode <;> simp_all [Role.destinations]
  rcases cases with rfl | rfl
  · exact ⟨_,square_key (hs.trans ht) ht,fields.first t ht s hs,Or.inl rfl⟩
  · exact ⟨_,square_key ht (hs.trans ht),fields.second t ht s hs,Or.inr rfl⟩

private theorem ordered_span {l : Layout} {a b : ℕ} (h : a < b) :
    l.banks+l.stride*a+l.stride ≤ l.banks+l.stride*b := by
  have n := Nat.mul_le_mul_left l.stride h
  rw [Nat.mul_succ] at n
  omega

/-- Every selected destination of the pair has this bit as its last writer. This applies
to both local shared stores and the single store of either remote receiving role. -/
theorem Layout.shared_lastWrite {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (d : Reg) (hd : d ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j
      (((rows (l.rowIndex s t)).bank team d).val+j) := by
  obtain ⟨k,hk,bk,orient⟩ := destination_key fields team hs ht hd
  have width := fields.width t ht s hs
  apply LastWrite.of_intervals (l.index_lt hs ht) hj sel d hd rfl
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    have before := ordered_span (l := l) hv
    omega
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    rcases lt_trichotomy v k with h | h | h
    · have before := ordered_span (l := l) h
      omega
    · rw [be,bk,h]
      exact Or.inl rfl
    · have before := ordered_span (l := l) h
      omega
  · intro n hin hn next hnsel e he
    have begins : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    obtain ⟨t',ht',s',hs',rfl⟩ := index_covered l (begins.trans hin.le) hn
    obtain ⟨v,hv,be,orient'⟩ := destination_key fields team hs' ht' he
    have w' := fields.width t' ht' s' hs'
    have endFit := ordered_span (l := l) hv
    refine ⟨by omega,?_⟩
    have ne : k ≠ v := by
      intro eq
      rcases orient with hk' | hk' <;> rcases orient' with hv' | hv' <;> rw [hk',hv'] at eq
      · obtain ⟨rfl,rfl⟩ := key_inj ht ht' eq
        exact Nat.lt_irrefl _ hin
      · have ⟨_,_⟩ := key_inj ht (hs'.trans ht') eq
        omega
      · have ⟨_,_⟩ := key_inj (hs.trans ht) ht' eq
        omega
      · obtain ⟨rfl,rfl⟩ := key_inj (hs.trans ht) (hs'.trans ht') eq
        exact Nat.lt_irrefl _ hin
    rcases Nat.lt_or_gt_of_ne ne with h | h <;> have := ordered_span (l := l) h <;> omega


/-- The first endpoint's actual store is final at the forward ordered view. -/
theorem Layout.shared_lastWrite_A {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesA : 13 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view s t+j) := by
  rw [← fields.first t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 13 writesA

/-- The second endpoint's actual store is final at the reverse ordered view. -/
theorem Layout.shared_lastWrite_B {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesB : 14 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view t s+j) := by
  rw [← fields.second t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 14 writesB

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataColumns
section
/-! # Correspondence of the two native seven-column encodings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

private theorem row_words (r : Row) : r.words.length = 7 := rfl

private theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

/-- Native scheduled rows have the destination columns used by `data_lastWrite`
whenever the public owner table encodes the fixed-stride bank allocation and the
shared-row appender retains the data prefix written by the native compiler. -/
theorem DataColumns.of_image {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (m : Memory w) (count : (d.directory pp lp).length ≤ l.count)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride)
    (recorded : ∀ i : Fin (d.directory pp lp).length, ∀ j : Fin 7,
      before (l.records+i.val*7+j.val) =
        (DataWriter.record emit (readings m) (d.directory pp lp)[i.val])[j.val]'j.isLt) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  have fields (i : Fin (d.directory pp lp).length) :=
    DataWriter.range_fields image al (i.isLt.trans_le count) emit m (d.directory pp lp)[i.val] (recorded i)
  refine ⟨fun i => ?_,fun i => (fields i).2.2.1.trans (owners i).1,
    fun i => (fields i).2.2.2.1,fun i => ?_⟩
  · apply Fin.ext
    have bound := (tableRange l after i).kind.isLt
    rw [(fields i).1] at bound ⊢
    rw [Fin.val_one',Nat.mod_eq_of_lt bound]
  · rw [(fields i).2.2.2.2.2.2,(owners i).2]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataMaterialized
section
/-! # The original data prefix in the combined native transfer table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The shared writer appends after every lowered delivery and updates only the
separate count word. Thus every scalar, including the absolute receiver address
and substituted source, survives with its initial data-row meaning. -/
theorem DataWriter.retained_record {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output) (count : g.dataCount = emit.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    {i : ℕ} (hi : i < emit.count) {r : Row}
    (raw : demandAt (readings m) (emit.input+i*7) = r)
    (fitted : ∀ x ∈ record emit (readings m) r, x < 2^w) (j : Fin 7) :
    before (emit.output+i*7+j.val) = (record emit (readings m) r)[j.val]'j.isLt := by
  rw [shared.outside]
  · have val := (publish_read emit pub m sep).2 i hi j
    change (publish emit pub m (emit.output+i*7+j.val)).val = _
    rw [val]
    unfold encoded
    simp only [List.getElem_map,raw]
    apply word_val
    exact fitted _ (List.getElem_mem j.isLt)
  · rw [frame]; have := j.isLt; rcases sep with lo | hi'; all_goals omega
  · left; unfold Cube.SharedRows.Layout.address; rw [output,count]; have := j.isLt; omega

/-- Feed the actual two consecutive writer outputs into the scheduler. A true cell-owner
table and the compacted placement records yield the exact columns used in the final
last-write proof. -/
theorem DataColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  apply DataColumns.of_image image al d pp lp owner origin stride emit m (data.trans_le full) owners
  intro i j; rw [sched]
  exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
