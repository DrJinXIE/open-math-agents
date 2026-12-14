-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0376x0
import OAI.Fused.B0364
import OAI.Fused.B0357
import OAI.Fused.B0239
import OAI.Fused.B0365

-- SOURCE OAI.Computability.BorderVNP.PackedBundleGeometryHeaders
section
/-! # Identifying the sorted header source with the actual native placement

The public circuit reads final owner and staging columns, computes private displacements,
and sorts the six fields. Its values coincide with the private-placement RAM image even
when the two operations are different blocks of the common reconstruction program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open private retained from OAI.Fused.B0376x0

variable {D s m n C d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Original-row public header program, prior to marker insertion and stable sorting. -/
noncomputable def geometryHeaders (old : Fin J → Fin s) (desc : ℕ) (cfg : Frame σ (Config C w))
    (shape : Fin J → Shape) : Frame σ (Pins J k w) :=
  headerFrame F.cells shape (geometryOperands F old desc cfg)

variable {N M : Network D P bits} (retain : Retains N M)
variable (cell : M.Site → Fin C) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- The scalar fields and owner of the actual circuit agree with the header read
from the real placement and retained-site view. Its relative address was constructed
from the original owner scan, so there is no read dependency on the prefix pass. -/
theorem geometryHeaders_values (l : PrivatePlacement.Layout) (before placed after : ℕ → ℕ)
    (run : l.Image before l.entries placed) (layoutFit : l.Fits w before)
    (keep : ∀ i : Fin l.entries, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (receive : ℕ) (origin : Fin l.entries → N.Site) (cfg : Frame σ (Config C w))
    (shape : Fin l.entries → Shape)
    (owners : ∀ i, l.owner before i.val = (cell (retain.site (origin i))).val)
    (supplied : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize M cell c)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+l.gap)
    (desc : l.desc < 2^w) (scanRoom : 2^Nat.clog 2 l.entries*l.desc < 2^w)
    (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (origin i)
    let old := siteID ∘ host
    let headers := fun i => geometryHeader retain siteID F (x:=x) l after receive origin i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    (∀ i, (headers i).siteSlot < 2^w) →
    (∀ i, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inl j))) = (cell (host i)).val) ∧
    ∀ i f, value (fun j => (geometryHeaders F old l.desc cfg shape).eval x (.inl (i,.inr (f,j)))) =
      scalar (headers i) f := by
  intro host old headers room
  let up := geometryOperands F old l.desc cfg
  have pin (i : Fin l.entries) :
      value (fun j => up.eval x (.inl (i,.inl j))) = (F.cells (cell (host i))).val := by
    simpa only [up,geometryOperands_owner,Function.comp_def,old] using net.owner (host i)
  refine ⟨fun i => ?_, fun i f => ?_⟩
  · simpa only [geometryHeaders,headerFrame_key] using (pin i).trans (code _)
  · let c := cell (host i)
    let ptr := after (receive+2*c.val+1)
    let amount := suppliedSize M cell c
    let off := PrivatePlacement.prefixCounts (l.owner before) l.desc i.val (l.owner before i.val)
    let base := value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl (old i)),j))
    have relative : value (fun j => up.eval x (.inl (i,.inr (false,j)))) = off :=
      geometryOperands_prefix F old l.desc cfg x (l.owner before)
        (fun a => (net.owner _).trans ((code _).trans (owners a).symm)) desc scanRoom i
    have address : (headers i).siteSlot = ptr+l.gap+amount+off := by
      change (rawHeader after l.raw receive i.val (shape i).copies base (shape i).fine (shape i).incoming
        (shape i).cap).siteSlot = _
      simp only [rawHeader,(keep i).1,(keep i).2,run.owner_eq layoutFit i.isLt,run.slots i.val i.isLt,owners i,supplied]
      dsimp [ptr,amount,off,c,host]
      rw [owners i]; omega
    have absRoom : ptr+l.gap+amount+off < 2^w := address ▸ room i
    have fetch := geometryOperands_receive F old l.desc cfg x c (ptr+l.gap) amount (config c)
      (SuppliedOffsets.cell_size M cell aux siteID edgeID portID F net fit c) (by omega)
    have stage : value (fun j => up.eval x (.inl (i,.inr (true,j)))) = base := by simp only [up,retained,base]
    have out := headerFrame_value F.cells shape up x i c (pin i) off base (ptr+l.gap+amount)
      relative stage fetch absRoom (copies i) (stride i) f
    have headerEq : (shape i).header (ptr+l.gap+amount+off) base = headers i := by
      rw [←address]; rfl
    exact out.trans (congrArg (fun h => scalar h f) headerEq)

variable {A b : ℕ}

/-- The private prefix and routing image of the same run identify the entire sorted
section with the six true geometry headers per retained site. The stable-sort output
may occur inside a larger shared geometry advice block. -/
theorem SectionSpec.of_geometryHeaders (head origin receive desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (cfg : Frame σ (Config C w)) (shape : Fin J → Shape)
    (before placed after mem : ℕ → ℕ) (dest : ℕ) (rect : C+6*J+C ≤ 2^b)
    (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (config : ∀ c : Fin C, value (fun j => cfg.eval x (.inl (c,j))) = after (receive+2*c.val+1)+gap)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m C J desc gap
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after receive original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc cfg shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l hs up geom run layoutFit keep room result
  have facts := geom.placed M cell aux siteID edgeID portID F net code fit host live origin before
  have owner (i : Fin J) : l.owner before i.val = (cell (host i)).val := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (facts.1 i)
  have supplied (c : Fin C) : before (l.supplied+c.val) = suppliedSize M cell c := by
    simpa only [l,RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using facts.2.1 c
  obtain ⟨keys,values⟩ := geometryHeaders_values F retain cell aux siteID edgeID portID net code fit
    l before placed after run layoutFit keep receive original cfg shape owner supplied config width scanRoom copies stride room
  exact SectionSpec.of_words up x (cell ∘ host) hs rect keysFit positionsFit keys values mem dest result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleBankConfig
section
/-! # Header configuration from the actual fixed-stride cell-bank allocator

The public circuit knows the fixed physical stride before the team chooses its
group coordinate. The later native allocation writes these same base pointers to
RAM. Only each bundle's two placement words need to survive the intervening stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} [Fintype σ] {w : ℕ}

private noncomputable def configPin (banks : CellBanks.Layout) (gap : ℕ) : Config banks.cells w → Expr Unit
  | .inl (c,j) => fixed (Fin.ofNat (2^w) (banks.bank c.val+gap)) j
  | .inr _ => .input ()

/-- Public fixed-stride receive-base and reserved-gap words plus the actual validity gate. -/
noncomputable def bankConfig (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    Frame σ (Config banks.cells w) := valid.step (configPin banks gap)

/-- All the hardwired configuration words have the pointers later installed by the native loop. -/
theorem bankConfig_value (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool)
    (mid : ℕ → ℕ) (c : Fin banks.cells) (room : banks.bank c.val+gap < 2^w) :
    value (fun j => (bankConfig (w:=w) banks gap valid).eval x (.inl (c,j))) =
      banks.written mid banks.cells (banks.dest+2*c.val+1)+gap := by
  rw [(banks.written_at mid c.isLt).2]
  simp only [bankConfig,Frame.step_eval,configPin]
  exact (fixed_value (valid.eval x) (Fin.ofNat (2^w) (banks.bank c.val+gap))).trans (Nat.mod_eq_of_lt room)

/-- Bank allocation never changes the source profile validity bit. -/
theorem bankConfig_valid (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool) :
    (bankConfig (w:=w) banks gap valid).eval x (.inr ()) = valid.eval x () := by
  simp [bankConfig,configPin,StatementCircuit.Expr.eval]

/-- One constant gate per configured pointer bit and one validity wire. -/
theorem bankConfig_size (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    (bankConfig (w:=w) banks gap valid).size ≤ valid.size+banks.cells*w+1 := by
  have h (p : Config banks.cells w) : (configPin banks gap p).size ≤ 1 := by cases p <;> rfl
  simpa only [bankConfig,Config,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one,Nat.add_assoc] using Frame.step_size_le valid (configPin banks gap) 1 h

variable {D s m n d k J A b : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M) (banks : CellBanks.Layout)
variable (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (F : Fields s m n banks.cells d k w σ) {x : σ → Bool}
variable (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- Identify the headers with the completed native allocator's physical memory in
the actual stage order. The shared circuit is independent of these later RAM images. -/
theorem SectionSpec.of_cellBanks (head origin desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (valid : Frame σ Unit) (shape : Fin J → Shape)
    (before placed mid mem : ℕ → ℕ) (dest : ℕ) (rect : banks.cells+6*J+banks.cells ≤ 2^b)
    (keysFit : banks.cells < 2^k) (positionsFit : 2^b ≤ 2^w)
    (baseRoom : ∀ c : Fin banks.cells, banks.bank c.val+gap < 2^w)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l after hs up geom run layoutFit keep apart room result
  have preserves (i : Fin J) : after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1) := by
    have hi := i.isLt
    exact ⟨(banks.written_outside mid banks.cells _ (by omega)).trans (keep i).1,
      (banks.written_outside mid banks.cells _ (by omega)).trans (keep i).2⟩
  exact SectionSpec.of_geometryHeaders F retain cell aux siteID edgeID portID net code fit head origin banks.dest
    desc gap original live (bankConfig banks gap valid) shape before placed after mem dest rect keysFit positionsFit
    (fun c => bankConfig_value banks gap valid x mid c (baseRoom c)) width scanRoom copies stride geom run layoutFit
    preserves room result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleRoutingReturn
section
/-! # Returning bundle-header and routing words from one shared geometry execution

The two stable-sort banks follow the ordinary routing and private-placement columns.
Further geometry output can follow them, retaining its original validity wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA ParseBatchSort PackedHistogram CellPacketGeometry CellAddressCircuit
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} [Fintype σ] {s m n d k w J A o b u W : ℕ} (banks : CellBanks.Layout)
variable (F : Fields s m n banks.cells d k w σ)

/-- The two dense sort banks for the true original site rows, with no extra native calls. -/
noncomputable def headerBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) : Frame σ (Fin (2^b+2^b) × Fin w) :=
  (geometry (source banks.cells b (geometryHeaders F old desc (bankConfig banks gap valid) shape))).select Sum.inl

/-- Append the rest of the required geometry result after the header words. -/
noncomputable def withHeaderBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rest : Frame σ (Outputs o w)) : Frame σ (Outputs ((2^b+2^b)+o) w) :=
  GeometryOutput.prepend (headerBanks banks F b old desc gap shape valid) rest

/-- The true geometry interpreter writes the routing rows, both header-sort banks,
and any additional public outputs to distinct consecutive intervals in its own RAM. -/
theorem routing_return (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) (rest : Frame σ (Outputs o w))
    (hk : k ≤ w) (width : w ≤ W) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s₀ : RoutingISA.Bank W) (m₀ : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    let suff := withHeaderBanks banks F b old desc gap shape valid rest
    let t := compile (RoutingOutputs.full F hk old ports suff) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let dest := l.dest+m*3+RoutingOutputs.count m banks.cells J A
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m₀ f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s₀ m₀ es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(RoutingOutputs.count m banks.cells J A+((2^b+2^b)+o))) w ∧
      RoutingOutputs.Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin (2^b+2^b), readings mz (dest+i.val) =
        value (fun j => (geometry (source banks.cells b up)).eval input (.inl (i,j)))) ∧
      (∀ i : Fin o, mz (dest+(2^b+2^b)+i.val) = word W (value (fun j => rest.eval input (.inl (i,j))))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m₀ addr := by
  intro up suff t input dest place physical accepted
  have pass : suff.eval input (.inr ()) = true := (GeometryOutput.prepend_valid ..).trans accepted
  obtain ⟨es,z,mz,run,ticks,image,out,keep⟩ := RoutingOutputs.export_runs F hk width old ports suff pins x pub mac
    s₀ m₀ f st L P l base start src fit space place physical pass
  refine ⟨es,z,mz,run,ticks,image,fun i => ?_,fun i => ?_,keep⟩
  · have result := congrArg Fin.val (out (i.castAdd o))
    simp only [suff,withHeaderBanks,GeometryOutput.prepend_first,Fin.val_castAdd,headerBanks,Frame.select_eval] at result
    exact result.trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width)))
  · simpa only [suff,withHeaderBanks,GeometryOutput.prepend_rest,Fin.val_natAdd,dest,Nat.add_assoc] using
      out (Fin.natAdd (2^b+2^b) i)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderFit
section
/-! # Word fit from the true capacity of each physical receive bank

Only descriptions placed in the same cell enter its stride bound. The fixed-stride
allocator supplies the remaining global address room.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA

variable (banks : CellBanks.Layout) (l : PrivatePlacement.Layout) {w : ℕ}
variable (bankFit : banks.Fits w) (before placed mid : ℕ → ℕ)

include bankFit

private theorem bank_end (c : Fin banks.cells) : banks.bank c.val+banks.stride < 2^w := by
  have step := Nat.mul_le_mul_right banks.stride (show c.val+1 ≤ banks.cells from c.isLt)
  rw [Nat.add_mul,one_mul] at step
  have hb := bankFit.bankRoom
  unfold CellBanks.Layout.bank
  omega

/-- The common configuration word fits whenever the reserved gap fits one stride. -/
theorem bankConfig_fits (gap : ℕ) (capacity : gap ≤ banks.stride) (c : Fin banks.cells) :
    banks.bank c.val+gap < 2^w :=
  (Nat.add_le_add_left capacity _).trans_lt (bank_end banks bankFit c)

/-- The absolute metadata slot in the actual post-allocation RAM is bounded by
the end of its owner's stride. This proves the per-header address premise of
`SectionSpec.of_cellBanks` from the native placement's own per-cell census. -/
theorem bankHeader_fits (layoutFit : l.Fits w before) (cells : l.cells = banks.cells)
    (run : l.Image before l.entries placed)
    (keep : ∀ i : Fin l.entries, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (apart : l.raw+2*l.entries ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw)
    (capacity : ∀ c : Fin banks.cells, before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val ≤ banks.stride)
    (i : Fin l.entries) (copies base fine incoming cap : ℕ) :
    (rawHeader (banks.written mid banks.cells) l.raw banks.dest i.val copies base fine incoming cap).siteSlot <
      2^w := by
  have hi := i.isLt
  let c : Fin banks.cells := ⟨l.owner before i.val,cells ▸ layoutFit.owners i.val hi⟩
  have hc := capacity c
  have endRoom := bank_end banks bankFit c
  have hpre : PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val ≤
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hi.le)
  let mem := banks.written mid banks.cells
  have owner : mem (l.raw+2*i.val) = c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).1.trans (run.owner_eq layoutFit hi))
  have slot : mem (l.raw+2*i.val+1) = before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).2.trans (run.slots i.val hi))
  change mem (banks.dest+2*mem (l.raw+2*i.val)+1)+mem (l.raw+2*i.val+1) < _
  rw [owner,slot,show mem (banks.dest+2*c.val+1) = banks.bank c.val from (banks.written_at mid c.isLt).2]
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileEnumeration
section
/-! # Grouping the physical six-slot tile directory by attached port and copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Crossing Inherited Diagonal.ExternalSew.GridHosts
open scoped Classical

/-- Grouping the physical row directory by original grouped port and copy permutes
the rows. Each of the six slots keeps the ordinal of its actual team and tile. -/
theorem ordinal_grouped_perm {R groups copies : ℕ} (V : ℕ) (count : groups*copies = R+1) :
    (List.finRange (6*(R+1)*V)).Perm
      ((Finset.univ.toList : List (Fin groups × Fin V)).flatMap fun p =>
        (Finset.univ.toList : List (Fin copies)).flatMap fun i =>
          (List.finRange 6).map fun j => ordinal R V ((teamBlocks groups copies count).symm (p.1,i),p.2,j)) := by
  apply List.Subperm.perm_of_length_le
  · apply (List.nodup_finRange _).subperm
    intro q _
    obtain ⟨⟨u,v,j⟩,rfl⟩ := (ordinal R V).surjective q
    let z := teamBlocks groups copies count u
    apply List.mem_flatMap.mpr
    refine ⟨(z.1,v),by simp,List.mem_flatMap.mpr ⟨z.2,by simp,?_⟩⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,by simp [z]⟩
  · simp [List.length_flatMap,List.map_const']
    rw [← count]
    exact le_of_eq (by ring)

/-- Filtering a global port directory by the original host gives precisely that
host's attached-port directory, with each port retaining its original name. -/
theorem attached_port_perm {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) :
    ((Finset.univ.toList : List P).filter fun p => decide (N.attach p = v)).Perm
      ((Finset.univ.toList : List (Attached N v)).map Subtype.val) := by
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    ((Finset.nodup_toList _).map Subtype.val_injective)).mpr
  intro p
  simp [Attached]

/-- Reindex a guarded pass over all original ports by the attached-port subtype.
The emitted rows may depend on the proof that a port belongs to the chosen host. -/
theorem grouped_attached_flatMap_perm {D : ℕ} {P α : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (emit : Attached N v → List α) :
    ((Finset.univ.toList : List P).flatMap fun p =>
      if h : N.attach p = v then emit ⟨p,h⟩ else []).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap emit) := by
  let f (p : P) := if h : N.attach p = v then emit ⟨p,h⟩ else []
  have skip (l : List P) : l.flatMap f = (l.filter fun p => decide (N.attach p = v)).flatMap f := by
    induction l with
    | nil => rfl
    | cons a as ih => by_cases h : N.attach a = v <;> simp [f,h,ih]
  change (Finset.univ.toList.flatMap f).Perm _
  rw [skip]
  have reindex := (attached_port_perm N v).flatMap_right f
  rw [List.flatMap_map] at reindex
  have onPort (a : Attached N v) : f a.val = emit a := by simp only [f,dite_eq_left a.property]
  simpa only [Function.comp_apply,onPort] using reindex

/-- Reading the physical six-slot rows through an owner-selecting partial decoder gives
the complete attached-port and copy roster, including all multiplicities. -/
theorem selected_slot_image {D R V groups copies : ℕ} {α : Type*} {bits : Fin groups × Fin V → ℕ}
    (count : groups*copies = R+1) (N : Network D (Fin groups × Fin V) bits) (v : N.Site)
    (read : Fin (6*(R+1)*V) → Option α) (emit : Attached N v → Fin copies → List α)
    (each : ∀ (p : Fin groups × Fin V) (i : Fin copies),
      (List.finRange 6).filterMap (fun j => read (ordinal R V ((teamBlocks groups copies count).symm
        (p.1,i),p.2,j))) = if h : N.attach p = v then emit ⟨p,h⟩ i else []) :
    ((List.finRange (6*(R+1)*V)).filterMap read).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap fun a =>
        (Finset.univ.toList : List (Fin copies)).flatMap (emit a)) := by
  have perm := (ordinal_grouped_perm V count).filterMap read
  simp only [List.filterMap_flatMap,List.filterMap_map,Function.comp_def,each] at perm
  apply perm.trans
  let chunks (a : Attached N v) := (Finset.univ.toList : List (Fin copies)).flatMap (emit a)
  have guard (p : Fin groups × Fin V) :
      ((Finset.univ.toList : List (Fin copies)).flatMap fun i =>
        if h : N.attach p = v then emit ⟨p,h⟩ i else []) =
        if h : N.attach p = v then chunks ⟨p,h⟩ else [] := by
    by_cases h : N.attach p = v <;> simp [h,chunks]
  simp only [guard]
  exact grouped_attached_flatMap_perm N v chunks

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end
