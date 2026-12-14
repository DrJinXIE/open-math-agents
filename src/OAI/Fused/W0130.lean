-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0119
import OAI.Fused.W0100
import OAI.Fused.W0007
import OAI.Fused.W0102
import OAI.Fused.B0370x1
import OAI.Fused.B0339
import OAI.Fused.B0376x1
import OAI.Fused.B0285x1
import OAI.Fused.W0080
import OAI.Fused.W0088
import OAI.Fused.W0097
import OAI.Fused.W0107

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalRate
section
/-! # Charging the concrete retained-history feeds and physical site lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open LiveWords Packing.Inherited FrozenTape CellSparse Packet VPVNP.VerifierNetwork

/-- One sparse lookup with three packed payload fields costs a cubic factor
in the largest address, field, and sort depth, per true reserved row. -/
theorem siteCost_cubic (a slots q k w W : ℕ) (hb : Nat.clog 2 ((a+1)+slots) ≤ W)
    (hq : q≤W) (hk : k≤W) (hw : w≤W) :
    siteCost a slots q k w ≤ 2000*((a+1)+slots+1)*(W+1)^3 := by
  let b := Nat.clog 2 ((a+1)+slots)
  have h : b≤W := hb
  have u : k+2*w ≤ 3*W := by omega
  have work : (q+1+(k+2*w))*8 + (((k+2*w)+b)+1+q) + b^2*(24*(((k+2*w)+b)+1+q)+1) +
      (k+2*w)*(60*q+16*(k+2*w)+33) + b^2*(24*((k+2*w)+b)+1) ≤ 1000*(W+1)^3 := by
    calc
      _ ≤ (W+1+(3*W))*8 + (((3*W)+W)+1+W) + W^2*(24*(((3*W)+W)+1+W)+1) +
          (3*W)*(60*W+16*(3*W)+33) + W^2*(24*((3*W)+W)+1) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  exact (Nat.mul_le_mul (pow_clog_le ((a+1)+slots)) work).trans (by ring_nf; rfl)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
variable (base : Fin (roster a S L).length → Fin (C+1))
variable (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)
local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "vol₀" => sourceVolume S L boxes rep

/-- The true chronological packet circuit, including its actual cell/bit/box
lookup, has only a cubic logarithmic overhead on the fixed public source
volume in addition to the producing frames themselves. -/
theorem Feeds.ordered_cubic (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W)
    (ws : Nat.clog 2 ((a+1)+(roster a S L).length)≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+16006010*vol₀*(W+1)^3 := by
  have coarse := F.ordered_size S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H W wk ww wq wp wd wb wh
  have mass : (a+1)+(roster a S L).length+1≤3*vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have slots : (roster a S L).length ≤ vol₀ := by simp only [sourceVolume,roster,List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]; omega
  have lookup := (siteCost_cubic a (roster a S L).length q k w W ws wq wk ww).trans
    (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 2000 mass))
  have width : q ≤ (W+1)^3 := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have anchors := Nat.mul_le_mul_right 8 (Nat.mul_le_mul slots width)
  have pos : 0<vol₀ := by unfold sourceVolume; omega
  have one : 0 < vol₀*(W+1)^3 := Nat.mul_pos pos (pow_pos (Nat.succ_pos _) _)
  simp only [Nat.mul_assoc] at lookup ⊢
  rw [show 16000000*vol₀*(W+1)^3 = 16000000*(vol₀*(W+1)^3) from Nat.mul_assoc ..] at coarse
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalActualPacketCost
section
/-! # Gate and output cost of the physically retained chronological packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History CellPacketGeometry.History.Native
open Packing.Inherited.FrozenTape CellSparse.Packet

variable {I X Y Move H Row₀ Payload₀ Row₁ Payload₁ Field Orig : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype Move] [Fintype H] [Fintype Row₀] [Fintype Payload₀] [Fintype Row₁] [Fintype Payload₁] [Fintype Field]
  {q d V E C b w L R n J v reserve a cap k dh dt qa : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C≤2^b)
  (p : Params) (vf : V≤2^w) (host width : Fin n → ℕ) (name : ℕ → ℕ → ℕ)
  (hb : b≤w) (old : Fin J → Fin V) (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w))
  (read : RouteRows.Pins Move q (d+1) V E w → Y) (controls : Fin v → Fin (2^w))
  (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) H)
  (F : Feeds ((Wires Move q d V E w b ⊕ Bool) ⊕ H) Row₀ Payload₀ Row₁ Payload₁ Field a dh dt k w)
  (S : Schema Row₀ Payload₀) (T : Schema Row₁ Payload₁) (boxes : Fin a → List (Source.Box Orig))
  (sh : ∀ r, (S.tags r).length≤cap) (th : ∀ r, (T.tags r).length≤cap)
  (priv : Fin (C+1) → Field) (rep : Fin (C+1) → List (List Field)) (hd : dh≤qa) (ht : dt≤qa)
  (room : a<2^qa) (croom : C<2^k) (hs : ∀ r, S.width r≤w) (hl : ∀ r, T.width r≤w)
  (base : Fin (roster a S T).length → Fin (C+1)) (pointer : Orig → (template S T boxes sh th priv rep).Fields)
  (pad : (roster a S T).length < 2^qa) (dest header : ℕ)

local notation3 (prettyPrint := false) "template₀" => template S T boxes sh th priv rep
local notation3 (prettyPrint := false) "packet₀" => F.ordered S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header
local notation3 "cables" => E+p.slots
local notation3 "sites" => (p.R+1)*p.sites
local notation3 (prettyPrint := false) "src₀" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation3 (prettyPrint := false) "B₀" => FieldExport.fields (TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width) p name

omit [Fintype I] in
/-- Count every gate of the returned native terminal frame and every emitted
word bit. The four actual chronological producers, current auxiliary source,
and retained pin frame enter the shared term once. Their packet data include
the entire final binding table and signed report metadata. -/
theorem retainedFeed_bits (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b≤L ∧ w≤L ∧ Nat.clog 2 R≤L)
    (wk : k≤L) (wa : qa≤L) (wp : (template₀).publicDepth≤L) (wd : (template₀).chunkDepth≤L)
    (wb : (template₀).recordDepth≤L) (wh : Nat.clog 2 ((roster a S T).length+(C+1))≤L)
    (wl : Nat.clog 2 ((a+1)+(roster a S T).length)≤L) :
    let o := Total (template₀).publicDepth (template₀).chunkDepth
    let out := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emit := Retained.emitter B₀ hb old id (Retained.privateControls B₀ old controls packet₀) (withSewnFields src₀) keep
    let shared := aux.size+keep.size+F.history.size+F.binding.size+F.table.size+F.field.size
    emit.size+out*w ≤ shared+(20000*R+16008000*sourceVolume S T boxes rep+v)*(L+1)^3 := by
  intro o out emit shared
  have packet := F.ordered_cubic S T boxes sh th priv rep hd ht room croom hs hl base pointer pad dest header L
    wk widths.2.1 wa wp wd wb wh wl
  have full := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep packet₀ rows key widths
  have count : o≤1280*sourceVolume S T boxes rep := (template₀).output_linear.trans
    ((Nat.mul_le_mul_left 20 (publicVolume_le_source S T boxes sh th priv rep)).trans_eq (by ring))
  have wide : w≤(L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have bits := Nat.mul_le_mul (Nat.add_le_add_left count (3*R+v)) wide
  have positive : 4≤4*R*(L+1)^3 := by
    have hr : 1≤R := by omega
    have hL : 1≤(L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    exact (by decide : 4≤4*1*1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hL)
  change emit.size+out*w ≤ aux.size+keep.size+(packet₀).size+16000*R*(L+1)^3+4+(3*R+v+o)*w at full
  change (packet₀).size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+
    16006010*sourceVolume S T boxes rep*(L+1)^3 at packet
  dsimp only [shared]
  simp only [Nat.add_mul,Nat.mul_assoc] at bits positive full packet ⊢
  omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalReturn
section
/-! # The single retained terminal execution publishes every actual cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The semantic memory image at this stage is determined by exactly its returned packet words. -/
theorem published_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      ram ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  have last := bindings F occupied portUsed boxes old fields valid z₀ h₀ N rows ports cell state physical sizeFit
    incoming (by omega) live used ordinal
  have room c : (BankBoxOrdinal.table (fun j => (c₀ j).val) boxes c).length < 2^w := by
    rw [BankBoxOrdinal.table_length]
    exact (Finset.sum_le_sum (fun i _ => by split <;> simp)).trans_lt boxRoom
  obtain ⟨tc,ts⟩ := table_values F occupied portUsed boxes old fields valid z₀ h₀ cp room
  obtain ⟨bits,ids⟩ := starts F boxes z₀ cp N rows ports cell state physical sizeFit fs resolved
  constructor
  · exact (f₀).buffers S (L₀) boxes sh lh priv reports read₀ c₀ off₀ box₀ N (fun v => (cell v).val)
      rows.site rows.edge ports state oldKey bindKey siteRoom keyRoom hs (fun _ => le_rfl) base pointer pad packetAt hdr
      fs hist last resolved bits ids tc ts wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
      bounds sourceRoom descRoom header _ words
  · intro c slot pb db eb sb bb ext
    exact placed_directory S (L₀) boxes sh lh priv reports ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀)
      c₀ off₀ box₀ N (fun v => (cell v).val) rows.site rows.edge ports state c hdr slot fs pb db eb sb bb ext
      hist last resolved bits ids

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- The contiguous packet result words identify every descriptor and every
real cell's network directory. This also applies after a longer native
preparation whose RAM contains these same words. -/
theorem published_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (words : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      value (fun j => (emit₀).eval read₀ (.inl (i,j)))) :
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) :=
  published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known
    reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) words

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- For the same native trace, expose the routing image and all per-cell packet
buffers, with exact identification of each real packet's network directory. -/
theorem returned (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result) :
    Image F original livePorts z₀ dest (readings result) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      (readings result) ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  obtain ⟨img,words⟩ := Retained.packet_return hk original livePorts keep aug ord fit x word F controls emit₀ src width run
  refine ⟨img,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header words

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryProfileReturn
section
/-! # Cell packets and all control words on a complete native profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator

/-- The actual output memory of any returning pin-and-geometry path contains
the declared packet words. The proof also covers words on which acceptance is
discovered only by observing a return. -/
theorem ProfilePaths.words_of_return {w k o time dest : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin k → Bool) → Memory w → Prop}
    (paths : ProfilePaths body k pub mac bank mem ok time dest words resident)
    (run : Returns body pub mac bank mem) :
    ∀ i, readings run.val.2.2 (dest+i.val) = words i := by
  obtain ⟨p,h⟩ := paths.outputs (paths.passes.mp ⟨run⟩)
  obtain ⟨g,rfl⟩ := p.surjective run
  exact (h g).2.2.2

end PackedHistoryCircuit

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs VPVNP RoutingISA.Evaluator

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Full positive preparations, including any fresh pin choices, expose the
cell assignments, routing arrays, declared control operands, every public
packet word and every opaque descriptor reference at their actual RAM
addresses. This applies before subsequent private cells are evaluated. -/
theorem prepared_packet (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (constants : ∀ bit, src.eval y₀ (.inr bit) = bit)
    {body : Code} {guess time : ℕ} {ok : Prop} {resident : (Fin guess → Bool) → Memory W → Prop}
    (paths : ProfilePaths body guess pub mac bank mem ok time dest
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) resident)
    (run : Returns body pub mac bank mem) :
    let out := readings run.val.2.2
    Image F original livePorts z₀ dest out ∧
    (∀ i : Fin (C+(J+C)), out (dest+s.edges*3+RoutingOutputs.count s.edges C J P+i.val) =
      value (fun j => (privateViews F original).eval z₀ (i,j))) ∧
    (∀ i, out (controlsBase dest s.edges C J P+i.val) = (controls i).val) ∧
    Published (G₀) (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer ((T₀).arguments ((f₀).arguments read₀) field₀)
      out ∧
    ∀ c : Fin C, ∀ slot publicBase descBase extBase scratch burst external,
      ((G₀).placed c.castSucc hdr slot fs publicBase descBase extBase scratch burst external).directory =
        FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val) rows.site rows.edge ports state c.val
          ((G₀).reports c.castSucc) := by
  intro out
  have wordImage := paths.words_of_return run
  obtain ⟨routing,owners,ctl,bytes⟩ := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest run.val.2.2 wordImage
  refine ⟨routing,owners,ctl,?_⟩
  exact published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state fs hist physical
    resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds sourceRoom descRoom header bytes

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedBundleOutput
section
/-! # Publishing and reading the two sorted bundle-header banks after the signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

/-- Consecutive output words from two frames over the same public input.
Adding the second field preserves every address of the first. -/
noncomputable def appendWords (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    Frame Γ (Fin (o+extra) × Fin w) :=
  (parallelFrame first second).select fun z =>
    Fin.addCases (fun i => Sum.inl (i,z.2)) (fun i => Sum.inr (i,z.2)) z.1

theorem appendWords_size (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    (appendWords first second).size = first.size+second.size := by
  simp [appendWords,parallelFrame_size]

theorem appendWords_first (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin o) (b : Fin w) :
    (appendWords first second).eval x (i.castAdd extra,b) = first.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_left,parallelFrame_eval_inl]

theorem appendWords_second (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin extra) (b : Fin w) :
    (appendWords first second).eval x (Fin.natAdd o i,b) = second.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_right,parallelFrame_eval_inr]

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The same physical path publishes the unchanged cell packet, the sorted
header payload and its inverse marker ranks. Reconstruction has the same
running time, original private choices and preserved lower memory in both
components of this conclusion. -/
theorem ProfilePaths.split_headerBanks
    {CodeBits native time dest : ℕ} {code : Code} {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8}
    {bank : RoutingISA.Bank native} {mem : Memory native} {ok : Prop} {resident : (Fin CodeBits → Bool) → Memory native → Prop}
    (paths : ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit both x word) resident) :
    ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^b+2^b)),
        readings run.val.2.2 (dest+o+i.val) = value (fun t =>
          (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  constructor
  · refine ⟨paths.passes,fun good => ?_,paths.memory⟩
    obtain ⟨E,all⟩ := paths.outputs good
    refine ⟨E,fun g => ⟨(all g).1,(all g).2.1,(all g).2.2.1,fun i => ?_⟩⟩
    have read := (all g).2.2.2 (i.castAdd (2^b+2^b))
    simpa only [emittedWords,Fin.val_castAdd,Retained.appendWords_first] using read
  · intro path i
    have read := paths.words_of_return path (Fin.natAdd o i)
    simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
      Frame.select_eval,Retained.branch,Nat.add_assoc] using read

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
section
/-! # Restoring the true owned cell from the native terminal geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs DiagonalTallyCellReports RoutingISA.SparseExterior RoutingISA.CompactMachine

variable {s : Shape} {n C d k w t cap q J P active reserve control : ℕ}
variable {X Y Z H R B E Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (fields : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (E × Fin w)) (valid : Z ⊕ Bool)
variable (S : FrozenTape.Schema R B)
local notation3 "L₀" => FinalTies.tieSchema s.edges n w
local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
variable (priv : Fin (C+1) → E) (reports : Fin (C+1) → List (List E))
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (original : Fin J → Fin s.sites) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 "y₀" => Retained.branch aug ord fit x word
local notation3 "z₀" => src.eval y₀
local notation3 "h₀" => keep.eval y₀
local notation3 "read₀" => Sum.elim z₀ h₀
local notation3 "c₀" => TerminalTable.cell F cp z₀
local notation3 "off₀" => TerminalTable.bitStart F z₀
local notation3 "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- A single genuine geometry return fixes both the public routing image and the
private packet directory for every real cell. After the sparse byte decoder, that
cell's input comprises its original private wires, full restored supply, and the
actual count-and-use tail of its owning team's report. -/
theorem returned_owned_cell (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (places : Fin (C+1) → CellPacket.Placed Orig) (shape : TypedBatch.SourceShape places G₀)
    (c : Fin C) (originalTables : (places c.castSucc).factors=fs)
    (l : ReportLayout) (r : ReportCell l) (cursor : LocalReportCursor)
    (reportFields : (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc=countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) l.gadgets l.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++r.bits) :
    logicalCell (places c.castSucc) (bindingRows r.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N (fun v => (cell v).val) rows.site rows.edge ports (fun i => (c₀ i).val) state c.val
          l.gadgets l.countWidth (supply++r.bits)) (bindingRows r.bundles cursor) := by
  obtain ⟨_,_,actual⟩ := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  let p := places c.castSucc
  have canonical := actual c (fun _ => 0) 0 0 0 0 0 []
  have placed : p.directory=((G₀).placed c.castSucc hdr (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (p.boxes.map (Source.factors p.factors)) p.rows p.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc)
        ((G₀).reports c.castSucc)
    simp only [p,shape.boxes,shape.records,shape.reports,originalTables]
  have target := placed.trans canonical
  rw [reportFields.2] at target
  have privateBits := (shape.privateWires c.castSucc).trans reportFields.1
  change CellInput.mk (BottomReports.appendRows p.directory _) (places c.castSucc).privateWires field.values = _
  rw [target,privateBits,restored]
  rfl

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedPlacements
section
/-! # The actual ordered signed descriptor operand at every packet placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (.inr j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual signed
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (.inr i) b

variable {p chunk dest header : ℕ} (mem : ℕ → ℕ) (dir : Directory (Fin a) (Fin J) (C+1))
    (fs : Fin J → List Factor) (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)

/-- Read the distinct markers, original descriptor pointer columns, and
cell metadata directly from the jointly published signed words. The
external, scratch and burst addresses come from the real task table. -/
theorem sourcePlacements (published : Published dir p chunk dest header ref (T.arguments args read) mem) :
    ∃ fit : C+1+dir.words.length+(C+1) ≤ 2^p,
    ∃ space : C+1+(Schema.coords (dir.referenceRows ref).length).length+(C+1) ≤ 2^chunk,
      let cells := atRanges (dest:=dest) (H:=header) dir ref fit space mem slot fs ext scratch burst external
      TypedBatch.SourceShape cells dir ∧
        ∀ c, CellMemory (cells c) ((cells c).publicBase+((Supplement.prefixParts (cells c)).flatMap Part.publicBuffer).length)
          (descriptorBank dest p+mem (descriptorBank dest p+(2^chunk+(Markers.stop space c).val))) mem := by
  exact published.places dir ref mem slot fs ext scratch burst external
    (sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read)

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedSourceDestination
section
/-! # The numerical slot of a signed template reference at its native receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open scoped Classical

/-- Every native private destination consists of the supplied prefix, the report gap,
and the earlier original rows in this cell, even for an empty description. -/
theorem private_displacement {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (old : ℕ → ℕ) (names : ∀ i : Fin dir.entries, old i.val=(cell (host i)).val) (j : Fin dir.entries) :
    (destination N cell edge port dir host live gap (.inl j)).2 =
      suppliedSize N cell (cell (host j))+gap+PrivatePlacement.prefixCounts old dir.description j.val (cell (host j)).val := by
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  have placed := base_private sc (cell ∘ host) key sizes dir.description old names j
  have volume : DataSlabs.size sc sizes (cell (host j))=suppliedSize N cell (cell (host j))+gap := by
    rw [show DataSlabs.size sc sizes _=_ from reservedSize (fun x : SuppliedWord N cell => x.1)
      (supplyWidth N cell) gap (cell (host j)),dataSlabs_size]
  exact placed.trans (congrArg (· + _) volume)

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords RoutingISA CellPacket
open Packing.CellAddresses Packing.CellAddressPhysical Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Reading an original reference through the genuine signed template gives the
absolute bank address computed from the named terminal network's native destination.
The address is independent of the saved history bus and scalar-reader payload. -/
theorem template_native_destination {s : Shape} {n C d k w t D a : ℕ} {Z H R B I P : Type}
    [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype P] {bits : P → ℕ}
    (dir : Directory.Layout) (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z)
    (portUsed : Fin n → Bool) (boxes : Fin s.sites → List (Source.Box (Fin dir.entries)))
    (bus : Frame (Z ⊕ H) (FrozenTape.Pins R B t)) (entry : Fin dir.entries → Fin s.sites)
    (arena stride gap g digits : ℕ) (valid : Z) (z : Z → Bool) (saved : H → Bool)
    (T : LiveWords.Template (Spare.Field C g digits (Fin dir.entries)) I (Fin dir.entries) a (C+1))
    (read : Fin a → I → ℕ) (N : Network D P bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin s.sites) (eid : N.Edge ↪ Fin s.edges) (pid : P ↪ Fin n)
    (phys : Represents N cell (fun v => (state v).size) sid eid pid F z)
    (sizes : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (names : ∀ j, entry j=sid (host j)) (fits : arena+C*stride<2^w)
    (extents : ∀ c : Fin C, Nat.le (suppliedSize N cell c+gap+dir.entries*dir.description) stride) (j : Fin dir.entries) :
    let packet := liveFrame F boxes entry arena stride gap dir.description g digits
    let args := (Terminal.feeds (s:=s) F occupied portUsed boxes bus packet valid).arguments (Sum.elim z saved)
    T.arguments args read (.inl (.inr j)) =
      arena+(cell (host j)).val*stride+(RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 := by
  intro packet args
  let c := cell (host j)
  let old := fun i : ℕ => if h : i<dir.entries then (cell (host ⟨i,h⟩)).val else 0
  have owners (i : Fin dir.entries) : old i.val=(cell (host i)).val := dite_eq_left i.isLt
  have displacement := RoutingOutputs.NativeDemands.private_displacement N cell eid pid dir host live gap old owners j
  have interval := RoutingOutputs.NativeDemands.private_description_interval N cell eid pid dir host live gap j
  have offset : (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 ≤ stride :=
    (Nat.le_add_right ..).trans (interval.2.trans (extents c))
  have endWord := Nat.mul_le_mul_right stride (show c.val+1≤C from c.isLt)
  rw [Nat.succ_mul] at endWord
  have limit : arena+stride*c.val+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val<2^w := by
    rw [Nat.mul_comm stride c.val]
    change (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 =
      suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val at displacement
    omega
  have strideBound : stride < 2^w := (Nat.le_mul_of_pos_left stride (Nat.zero_lt_of_lt c.isLt)).trans_lt
    ((Nat.le_add_left ..).trans_lt fits)
  have volume : dir.entries*dir.description<2^w :=
    ((Nat.le_add_left ..).trans (extents c)).trans_lt strideBound
  have len : dir.description≤dir.entries*dir.description := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt j.isLt)
  have mask (u : Fin C) : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0)<2^w := by
    have bound : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0) ≤ dir.entries*dir.description := by
      calc
        _ ≤ ∑ _ : Fin dir.entries, dir.description := Finset.sum_le_sum fun i _ => by split <;> simp
        _ = _ := by simp
    exact bound.trans_lt volume
  have atSlot := pointer_read F boxes entry arena stride gap dir.description g digits N cell state sid eid pid z phys
    sizes host names old owners (len.trans_lt volume) mask j limit
  refine (sourcePointer F occupied portUsed boxes bus entry arena stride gap dir.description g digits valid z saved T read j).trans
    (atSlot.trans ?_)
  rw [displacement]
  simp only [Nat.mul_comm stride (cell (host j)).val,Nat.add_assoc]

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFieldRuntime
section
/-! # Field pointer pins on the shared saved-history input and the real placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports RoutingISA

variable {a m n C k w d entries A : ℕ} {σ H O : Type} [Fintype σ] [Fintype H]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The public terminal bus supplies all field pins, alongside the independently
saved historical row tape of the native geometry emitter. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  PackedHistoryCircuit.Retained.lift (frame F boxes entry arena stride gap desc g digits)

/-- Adding the saved-history pin bus preserves every selected field bit. -/
theorem liveFrame_eval (x : σ → Bool) (tape : H → Bool) (p : Spare.Field C g digits (Fin entries) × Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape) p =
      (frame F boxes entry arena stride gap desc g digits).eval x p :=
  PackedHistoryCircuit.Retained.lift_eval _ x tape p

/-- The saved-history input bus requires no further gates for the finite field words. -/
theorem liveFrame_size :
    (liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size :=
  PackedHistoryCircuit.Retained.lift_size _

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin entries → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin A → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation "pl" => RoutingOutputs.privateLayout head origin m C entries desc gap

include physical code fit sites in
/-- The finite emitter's original-site word agrees with the physical RAM reader,
including the global placement row and the absolute receiving-bank address. -/
theorem pointer_runtime (tape : H → Bool)
    (geo : RoutingOutputs.Image F (sid ∘ host) (port ∘ live) x origin before)
    (image : (pl).Image before entries placed) (bounds : (pl).Fits w before)
    (i : Fin entries) (ptr : mem (head+64)=(pl).raw)
    (row : Directory.ISA.placement mem (pl).raw i=Directory.ISA.placement placed (pl).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    value (fun b => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape)
      (pointerField g digits i,b))=opaqueFrameSlot mem head i := by
  simpa only [liveFrame_eval,frame,Frame.select_eval,transpose,pointerField,SignedFields.pointer_bits,
    SignedFields.pointers,Frame.subst_eval] using
    OpaqueSlots.fromBank_runtime F N cell aux sid edge port physical code fit entry host sites live head origin
      arena stride gap desc before placed mem boxes geo image bounds i ptr row receive room

end CellPacketGeometry.History.Native.FiniteFields

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (pointerField g digits j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual finite-field
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,b)


open CellAddressPhysical CellAddresses RoutingOutputs

variable {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin s.sites)
    (edge : N.Edge ↪ Fin s.edges) (port : P ↪ Fin n) (physical : Represents N cell aux sid edge port F z)
    (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin J → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin ports → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "layout" => privateLayout head origin s.edges C J desc gap

include physical code fit sites in
/-- The opaque reference in the emitted directory points to the address actually read
by the native receiver, including its physical cell bank and original row offset. -/
theorem sourcePointer_runtime (i : Fin J)
    (geo : Image F (sid ∘ host) (port ∘ live) z origin before)
    (image : (layout).Image before J placed) (bounds : (layout).Fits w before)
    (ptr : mem (head+64)=(layout).raw)
    (row : Directory.ISA.placement mem (layout).raw i=Directory.ISA.placement placed (layout).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    T.arguments args read (ref i) = opaqueFrameSlot mem head i := by
  have actual := pointer_runtime F boxes entry arena stride gap desc g digits N cell aux sid edge port
    physical code fit host sites live head origin before placed mem saved geo image bounds i ptr row receive room
  have reported := sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read i
  exact reported.trans ((congrArg (ParseBatchSort.value (w:=w))
    (funext (fun bit => (liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,bit)).symm))).trans actual)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedTerminalOperands
section
/-! # Field-valued private operands from a returning native terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse Packet
open CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort LiveWords SiteWords
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM PackedHistoryCircuit
open Packing.RoutingOutputs FiniteEvaluator RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open RoutingISA.TypedTaskBuilder

variable {s : Shape} {n C d k w t cap q J P active reserve control g digits : ℕ}
variable {X Y Z H R B Orig Saved : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype Saved]
variable (F : Fields s.sites s.edges n C d k w (Z ⊕ Bool)) (occupied : Fin s.edges → Z ⊕ Bool) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : VPVNP.VerifierNetwork.Frame ((Z ⊕ Bool) ⊕ H) (FrozenTape.Pins R B t))
variable (original : Fin J → Fin s.sites) (arena stride gap desc : ℕ) (valid : Z ⊕ Bool)
local notation3 (prettyPrint := false) "fields" => FiniteFields.liveFrame (H:=H) F boxes original arena stride gap desc g digits
variable (S : FrozenTape.Schema R B)
local notation3 (prettyPrint := false) "L₀" => FinalTies.tieSchema s.edges n w
local notation3 (prettyPrint := false) "f₀" => feeds F occupied portUsed boxes old fields valid
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, ((FinalTies.tieSchema s.edges n w).tags r).length≤cap)
local notation3 (prettyPrint := false) "priv" => FiniteFields.priv (C:=C) (entries:=J) g digits
local notation3 (prettyPrint := false) "reports" => FiniteFields.rep (C:=C) (entries:=J) g digits
local notation3 (prettyPrint := false) "T₀" => template S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
variable (hs : ∀ r, S.width r≤w) (oldKey : t≤q) (bindKey : d≤q) (siteRoom : s.sites<2^q) (keyRoom : C+1<2^k)
variable (base : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length → Fin (C+1))
variable (pointer : Orig → (template S (FinalTies.tieSchema s.edges n w) boxes sh lh
  (FiniteFields.priv (C:=C) (entries:=J) g digits) (FiniteFields.rep (C:=C) (entries:=J) g digits)).Fields)
variable (pad : (roster s.sites S (FinalTies.tieSchema s.edges n w)).length<2^q) (hdr : ℕ)

variable (hk : k≤w) (livePorts : Fin P → Fin n) (controls : Fin control → Fin (2^w))
variable (src : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) (Z ⊕ Bool))
variable (keep : VPVNP.VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ Saved) H)
variable (aug : VPVNP.VerifierNetwork.Frame (X ⊕ Y) (Saved ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool) (cp : 0<C)
local notation3 (prettyPrint := false) "y₀" => Retained.branch aug ord fit x word
local notation3 (prettyPrint := false) "z₀" => src.eval y₀
local notation3 (prettyPrint := false) "h₀" => keep.eval y₀
local notation3 (prettyPrint := false) "read₀" => Sum.elim z₀ h₀
local notation3 (prettyPrint := false) "c₀" => TerminalTable.cell F cp z₀
local notation3 (prettyPrint := false) "off₀" => TerminalTable.bitStart F z₀
local notation3 (prettyPrint := false) "box₀" => TerminalTable.boxStart F boxes cp z₀
local notation3 (prettyPrint := false) "field₀" => fun (i : Fin (roster s.sites S (FinalTies.tieSchema s.edges n w)).length) =>
  scalarArgs (cap := cap) S (FinalTies.tieSchema s.edges n w) (old.eval read₀) ((f₀).binding.eval read₀) off₀ box₀
    ((roster s.sites S (FinalTies.tieSchema s.edges n w)).get i)
local notation3 (prettyPrint := false) "G₀" => directory S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports
  ((f₀).arguments read₀) (old.eval read₀) ((f₀).binding.eval read₀) c₀ off₀ box₀

variable {D : ℕ} {Port : Type} [Fintype Port] {bits : Port → ℕ} (N : Network D Port bits)
variable (rows : Rows s N) (ports : Port ↪ Fin n) (A : Type) (semantic : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
local notation3 (prettyPrint := false) "cell" => number ∘ semantic
variable {W : ℕ} {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : RoutingISA.Bank W}
variable {mem result : Memory W} {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 (prettyPrint := false) "packetAt" => Retained.packetBase dest s.edges C J P control
local notation3 (prettyPrint := false) "emit₀" => (f₀).ordered S (FinalTies.tieSchema s.edges n w) boxes sh lh priv reports oldKey bindKey siteRoom
  (Nat.lt_trans (Nat.lt_succ_self C) keyRoom) hs (fun _ => le_rfl) base pointer pad packetAt hdr

/-- Extend a physical real-or-spare cell table to the native natural-numbered scan. -/
def placeAt {O : Type} (p : Fin (C+1) → Placed O) (j : ℕ) : Placed O :=
  p ⟨min j C,Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem placeAt_slot {O : Type} (p : Fin (C+1) → Placed O) (c : Fin (C+1)) :
    placeAt p c.val = p c :=
  congrArg p (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private theorem reported_operands {ram : ℕ → ℕ} (fs : Orig → List Factor)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
(slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
    (published : Published G₀ (T₀).publicDepth (T₀).chunkDepth packetAt hdr pointer
      ((T₀).arguments ((f₀).arguments read₀) field₀) ram)
    (canonical : ∀ c : Fin C, ∀ sl pb db eb sb bb ext,
      ((G₀).placed c.castSucc hdr sl fs pb db eb sb bb ext).directory =
        FinalCell.directory (fun j => (c₀ j).val) N (fun v => (cell v).val) rows.site rows.edge ports state
          c.val ((G₀).reports c.castSucc)) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  obtain ⟨fitPublic,fitDescriptors,real,memory⟩ := published.places G₀ pointer ram
    slot fs externalBase scratch burst external address
  refine ⟨fitPublic,fitDescriptors,?_⟩
  intro places
  refine ⟨memory,?_⟩
  intro l source geom i c owned countFit p logical
  have shape : TypedBatch.SourceShape (fun c : Fin (C+1) => placeAt places c.val) G₀ := by
    simpa only [placeAt_slot] using real
  have factors : (placeAt places (number c).val).factors=fs := by
    rw [show (number c).val = (number c).castSucc.val from rfl,placeAt_slot]
    rfl
  have actual := canonical (number c) (fun _ => 0) 0 0 0 0 0 []
  have numeric := FiniteFields.directory_named F boxes original arena stride gap desc g digits N semantic number state
    rows.site rows.edge ports physical sizeFit S (L₀) sh lh (old.eval read₀) ((f₀).binding.eval read₀)
    c₀ off₀ box₀ c countFit
  have args : (f₀).arguments read₀ = FiniteFields.operand F boxes original arena stride gap desc g digits (x:=z₀) := by
    funext v
    apply congrArg (ParseBatchSort.value (w:=w))
    funext bit
    exact FiniteFields.liveFrame_eval F boxes original arena stride gap desc g digits z₀ h₀ (v,bit)
  apply Merged.produced_row_operands N semantic number rows.site rows.edge ports state c₀
    (fun v => TerminalTable.cell_live F N cell rows.site rows.edge ports state cp physical v)
    G₀ (placeAt places) shape fs g digits c l source geom i owned factors actual
  rw [args]
  exact numeric

/-- The real geometry subroutine fixes the marker memory and launch operands of every compact finite-field row. -/
theorem returned_finite_operands (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W) (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords aug ord fit (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep) x word) es after result)
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := returned F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey siteRoom
    keyRoom base pointer pad hdr hk original livePorts controls src keep aug ord fit x word cp N rows ports cell state fs
    hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows vectors limit
    limitRoom bounds sourceRoom descRoom header width run
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.2.1 receive.2.2

/-- The complete front-receipt words determine the same finite-field launch data. -/
theorem returned_finite_operands_of_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (width : w≤W)
    (constants : ∀ bit, src.eval y₀ (.inr bit)=bit)
    (front : ∀ i, readings result (dest+i.val) = ParseBatchSort.value (fun j =>
      (Retained.emitter F hk original livePorts (Retained.privateControls F original controls emit₀)
        src keep).eval y₀ (i,j)))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have sectionWords := Retained.packet_image_of_words F hk width original livePorts controls emit₀ src keep
    y₀ constants dest result front
  have receive := published_words F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header sectionWords.2.2.2
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- The returned packet words in an arbitrary native memory image determine all field launch operands. -/
theorem returned_finite_operands_in_ram (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (ram : ℕ → ℕ) (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), ram (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        ram slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+ram (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) ram) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work := by
  have receive := published_ram F occupied portUsed boxes old fields valid S sh lh priv reports hs oldKey bindKey
    siteRoom keyRoom base pointer pad hdr (control := control) src keep aug ord fit x word cp N rows ports cell state
    fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom capRoom three known reportRows
    vectors limit limitRoom bounds sourceRoom descRoom header ram packetWords
  exact reported_operands (F := F) (occupied := occupied) (portUsed := portUsed) (boxes := boxes)
    (old := old) (original := original) (arena := arena) (stride := stride) (gap := gap) (desc := desc)
    (valid := valid) (S := S) (sh := sh) (lh := lh) (pointer := pointer) (hdr := hdr)
    (src := src) (keep := keep) (aug := aug) (ord := ord) (fit := fit) (x := x) (word := word) (cp := cp)
    (N := N) (rows := rows) (ports := ports) (A := A) (semantic := semantic) (number := number) (state := state)
    fs physical sizeFit slot address externalBase scratch burst external receive.1 receive.2

/-- After placement uses the scratch prefix, the retained packet suffix still determines each field-valued launch. -/
theorem returned_finite_operands_of_packet_words (fs : Orig → List Factor)
    (hist : S.Image (old.eval read₀) (rows.site.trans Fin.valEmbedding) state)
    (physical : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z₀)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
    (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (ordinal : ∀ i, (F.sites i).val=i.val)
    (live : ∀ i, z₀ (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports)
    (wide : 2^(T₀).recordDepth≤2^(w+k)) (boxRoom : (∑ i, (boxes i).length)<2^w)
    (rowRoom : S.rows.length+(L₀).rows.length<2^w) (capRoom : cap<2^w) (three : 3<2^w)
    (known : ∀ i n, n∈boxWords (boxes i) → n<2^w) (reportRows : ∀ c, (reports c).length<2^w)
    (vectors : ∀ c r, r∈reports c → r.length<2^w) (limit : Fin C → ℕ) (limitRoom : ∀ c, limit c<2^w)
    (bounds : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (c₀ i).val) N (fun v => (cell v).val)
      rows.site rows.edge ports state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (sourceRoom : packetAt+2^(T₀).publicDepth<2^w) (descRoom : 2^(T₀).chunkDepth≤2^w) (header : hdr<2^w)
    (packetWords : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), readings result (packetAt+i.val) =
      ParseBatchSort.value (fun j => (emit₀).eval read₀ (.inl (i,j))))
    (slot : Orig → ℕ) (address : ∀ j, (T₀).arguments ((f₀).arguments read₀) field₀ (pointer j)=slot j)
    (externalBase scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    ∃ fitPublic fitDescriptors,
      let places := atRanges (p := (T₀).publicDepth) (d := (T₀).chunkDepth) (dest := packetAt) (H := hdr) G₀ pointer fitPublic fitDescriptors
        (readings result) slot fs externalBase scratch burst external
      (∀ j, CellMemory (places j) ((places j).publicBase+
          ((Supplement.prefixParts (places j)).flatMap Source.Part.publicBuffer).length)
        (descriptorBank packetAt (T₀).publicDepth+readings result (descriptorBank packetAt (T₀).publicDepth+
          (2^(T₀).chunkDepth+(Markers.stop fitDescriptors j).val))) (readings result)) ∧
      ∀ (l : CellControlRows.Layout) (source : ℕ → ℕ) (geom : ℕ → ℕ) (i : ℕ) (c : A),
        globalCell l.toLayout source i = (number c).val →
        (Merged.site N semantic c rows.site rows.edge ports state).size+digits*g ≤ 2^w →
        let p := (Batch.produced l source (placeAt places) geom (fun _ => []) i).placed
        let logical := Merged.site N semantic c rows.site rows.edge ports state
        p.directory = Placement.packet N semantic c rows.site rows.edge ports state (Reports.fields logical.size g digits) ∧
          p.privateWires = logical.work :=
  returned_finite_operands_in_ram F occupied portUsed boxes old original arena stride gap desc valid S sh lh hs
    oldKey bindKey siteRoom keyRoom base pointer pad hdr (control:=control) src keep aug ord fit x word cp N rows
    ports A semantic number state fs hist physical resolved sizeFit incoming ordinal live used wide boxRoom rowRoom
    capRoom three known reportRows vectors limit limitRoom bounds sourceRoom descRoom header (readings result) packetWords
    slot address externalBase scratch burst external

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end
