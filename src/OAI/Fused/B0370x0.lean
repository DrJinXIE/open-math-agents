-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0357
import OAI.Fused.B0346
import OAI.Fused.B0339
import OAI.Fused.B0324

-- SOURCE OAI.Computability.BorderVNP.PackedRoutingCost
section
/-! # Sparse public cost of all routing, placement, and owned-cell output wires

The three batched table operations and their sorts use the sparse physical row
capacities. The extra cost is linear in that capacity, times a cubic polynomial
in the pointer and word lengths. No bit-expanded cable directory is scanned.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews GeometryFrameEncoding VPVNP.VerifierNetwork
open scoped Classical

variable {s m n C d k w J A o L R : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private theorem lookup_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+1+y)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+16*y+33)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+1+L)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+16*L+33)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem sort_poly {x y z : ℕ} (hx : x ≤ L) (hy : y ≤ L) (hz : z ≤ L) :
    ((x+y)*(30*x+8)+((y+z)+1+x)+z^2*(24*((y+z)+1+x)+1)+y*(60*x+40*y+63)+z^2*(24*(y+z)+1)) ≤
      500*(L+1)^3 := by
  calc
    _ ≤ ((L+L)*(30*L+8)+((L+L)+1+L)+L^2*(24*((L+L)+1+L)+1)+L*(60*L+40*L+63)+L^2*(24*(L+L)+1)) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L]

private theorem padded {x : ℕ} (h : x ≤ R) (pos : 0 < R) : 2^(Nat.clog 2 x) ≤ 2*R := by
  by_cases hx : x=0
  · subst x; simp; omega
  · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero hx)).le.trans (by omega)

set_option maxHeartbeats 500000 in
/-- Explicit joint bound for the real output frame, including extra original-box
and cell marker rows. R bounds the sum of static site, edge, cell, port and original
row capacities; L bounds the largest word width and the binary sorting logarithm. -/
theorem full_size_le (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    (full F hk old ports (withPrivateViews F old rest)).size ≤ rest.size + 15000*R*(L+1)^3 := by
  obtain ⟨hd,hk',hw,log⟩ := widths
  let unit := R*(L+1)^3
  have baseRows : 1+(((m+C)+(s+C))+(((m+m)+n)+C))+J+A ≤ R := rows
  have p : 0 < R := by omega
  have lrows : s+(m+m+n) ≤ R := by omega
  have arows : CellAddressCircuit.count s m n C ≤ R := by omega
  have qrows : C+(m+m+n) ≤ R := by omega
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans log
  have label : labelBound s m n d k ≤ 1000*unit := by
    unfold labelBound
    exact (Nat.mul_le_mul (padded lrows p) (lookup_poly hd hk' (logBound _ lrows))).trans (by dsimp [unit]; ring_nf; rfl)
  have address : gateBound s m n C d k w ≤ 2001*unit := by
    have part := Nat.mul_le_mul (padded arows p) (sort_poly hk' hw (logBound _ arows))
    have part' : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
    have up : 1 ≤ unit := Nat.mul_pos p (by positivity : 0 < (L+1)^3)
    dsimp only [gateBound]
    rw [part'] at part
    omega
  have source := CellAddressViews.frame_size F
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at source
  have viewRows : m+m+n+(s+3*C) ≤ R := by omega
  have poly₁ : w*(60*k+16) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 60*k+16 ≤ 60*L+16)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have viewCost := Nat.mul_le_mul viewRows poly₁
  have scale (c : ℕ) : R*(c*(L+1)^3) = c*unit := by unfold unit; ring
  rw [scale] at viewCost
  have src : (CellAddressViews.frame F).size ≤ 3101*unit := by
    rw [Nat.mul_assoc (m+m+n+(s+3*C))] at source
    omega
  have lab := (labels_size F).trans label
  have off := SuppliedOffsets.frame_size F
  have qt := Nat.mul_le_mul (padded qrows p) (lookup_poly hk' hw (logBound _ qrows))
  have qr : 2*R*(500*(L+1)^3) = 1000*unit := by unfold unit; ring
  rw [qr] at qt
  have sub : w*(100*(w+1)) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 100*(w+1) ≤ 100*(L+1))).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have qc := Nat.mul_le_mul (show m+m+n+C ≤ R by omega) sub
  rw [scale] at qc
  have offsets : (SuppliedOffsets.frame F).size ≤ 5201*unit := by
    dsimp only at off
    rw [Nat.mul_assoc (m+m+n+C)] at off
    omega
  have ft := tail_size F hk old ports
  have tw : count m C J A ≤ 2*R := by unfold count; omega
  have oneWord : w ≤ (L+1)^3 := by nlinarith only [hw,Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have bits := Nat.mul_le_mul tw oneWord
  have two : 2*R*(L+1)^3 = 2*unit := by unfold unit; ring
  rw [two] at bits
  have cb := CableTriples.frame_size F hk (le_refl w)
  have cm : m*3 ≤ R := by omega
  have per : w*(30*k+30*w+11) ≤ 100*(L+1)^3 :=
    (Nat.mul_le_mul hw (by omega : 30*k+30*w+11 ≤ 60*L+11)).trans (by nlinarith only [Nat.zero_le (L^3),Nat.zero_le (L^2),Nat.zero_le L])
  have cc := Nat.mul_le_mul cm per
  rw [scale] at cc
  rw [Nat.mul_assoc (m*3)] at cb
  simp only [full,withPrivateViews,GeometryOutput.prepend_size,privateViews_size]
  rw [show 15000*R*(L+1)^3 = 15000*unit by unfold unit; ring]
  omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingCompiled
section
/-! # Native routing export on the output of the actual compressed history

The public geometry history runs once, followed by the two hardwired sewing
constants and the full routing/placement frame. Only the underlying profile
pins of the history are inputs to the native advice interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]
    (F : Fields s m n C d k w σ)

/-- Select the precise compiled image from all native result words. -/
theorem of_packed_words (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (y : σ → Bool) (origin : ℕ) (mz : Memory W)
    (raw : ∀ i : Fin (m*3+(count m C J A+o)), mz (origin+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j)))) :
    Image F old ports y origin (readings mz) ∧
      ∀ i : Fin o, mz (origin+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j))) := by
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i c
    have a := raw ((CableTriples.index i c).castAdd _)
    simp only [full,GeometryOutput.prepend_first,Fin.val_castAdd,CableTriples.index_val] at a
    simpa only [readings,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (CableTriples.frame_value F hk le_rfl y i c)
  · intro col
    have a := raw (Fin.natAdd (m*3) ((order col).castAdd o))
    simp only [full,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,Fin.val_castAdd,Fin.val_natAdd] at a
    simpa only [readings,bases,Nat.add_assoc] using ((congrArg Fin.val a).trans (convert _)).trans
      (tail_value F hk old ports y col)
  · intro i
    simpa only [full,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using
      raw (Fin.natAdd (m*3) (Fin.natAdd (count m C J A) i))

/-- Run the selected sparse history and every downstream routing word in the same
native gate program. The history's output fields are derived from its profile bits. -/
theorem history_export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : Frame σ (Outputs o w)) (history : Frame γ σ) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let program := (full F hk old ports rest).subst history
    let t := compile program pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := history.eval input
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports y l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro program t input y place phys valid
  have good : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true := by
    rw [GeometryOutput.compiled_valid]
    simpa only [program,Frame.subst_eval,full,GeometryOutput.prepend_valid] using valid
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s0 m0 f st L P l base start src t x fit space place phys good
  have raw (i : Fin (m*3+(count m C J A+o))) : mz (l.dest+i.val) =
      word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply (out.words i).trans
    apply congrArg (word W)
    apply congrArg value
    funext j
    exact (bit_eval program pins i j _).trans (Frame.subst_eval ..)
  obtain ⟨image,remaining⟩ := of_packed_words F hk width old ports rest y l.dest mz raw
  exact ⟨es,z,mz,run,ct,image,remaining,fun addr ha hb hc hd he =>
    (out.outside addr (Or.inl ha) (Or.inl hb) (Or.inl hc) (Or.inl hd)).trans (st.image_outside m0 (Or.inl he))⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingSewn
section
/-! # Export of the genuine final sewn network from its measured public history

The static exterior rectangle supplies exactly four possible interval rows per
original grid block. Only occupied pieces have positive width. The original site
pins are fixed across histories, while their present owners come from the shared
history's output. No new guesses are introduced by the routing export.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {D s old n C d k w J o u W : ℕ} {σ γ : Type*} [Fintype σ] [Fintype γ]

/-- The native output represents the physical grouped and sewn network, with both
interior and exterior cables in the checked ordinal order and every free port in
team-major order. Only the previous (pre-sewing) sparse history is required. -/
theorem sewn_export_runs (p : Params) (hp : p.Valid) {A P₀ : Type} {bits : A → ℕ}
    (N : Network D A bits) (lane : P₀ ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P₀} (hosts : BlockHosts (FineView.layout N lane) phys p.g)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin old) (portID : A ↪ Fin n)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ)
    (hostNames : ∀ (t : Fin (p.R+1)) i, i < p.sites → name t.val i = (F.sites (siteID (hosts.host (t,i)))).val)
    (groupFits : p.g < 2^w) (hk : k ≤ w) (width : w ≤ W) (oldPins : Fin J → Fin s)
    (rest : Frame (σ ⊕ Bool) (Outputs o w)) (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let M := finalLayout p hosts
    let B := fields F p name
    let hist := withSewnFields source
    let t := compile ((full B hk oldPins id rest).subst hist) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let y := hist.eval input
    Represents N cell aux siteID edgeID portID F (source.eval input) →
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval y (.inr ()) = true →
      Represents M cell aux siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding B y ∧
      ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
        traceCost es ≤ GeometryAdvice.cost W u t.size ((old+p.slots)*3+(count (old+p.slots) C J ((p.R+1)*p.sites)+o)) w ∧
        Image B oldPins id y l.dest (readings mz) ∧
        (∀ i : Fin o, mz (l.dest+(old+p.slots)*3+count (old+p.slots) C J ((p.R+1)*p.sites)+i.val) =
          word W (ParseBatchSort.value fun j => rest.eval y (.inl (i,j)))) ∧
        ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro M B hist t input y before place actual valid
  exact ⟨frame_represents p hp N lane hosts cell aux siteID edgeID portID F source input before name hostNames groupFits,
    history_export_runs B hk width oldPins id rest hist pins x pub mac s0 m0 f st L P l base start src fit space
      place actual valid⟩

/-- The same history is charged once when appended to the actual full export, with
all private-marker and original staging outputs. -/
theorem sewn_export_size {s old n C d k w J o L R : ℕ} (p : Params)
    (F : Fields s old n C d k w σ) (source : Frame γ σ) (name : ℕ → ℕ → ℕ) (hk : k ≤ w)
    (oldPins : Fin J → Fin s) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count s (old+p.slots) ((p.R+1)*p.sites) C+J+((p.R+1)*p.sites) ≤ R)
    (widths : d ≤ L ∧ k ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let B := fields F p name
    ((full B hk oldPins id (withPrivateViews B oldPins rest)).subst (withSewnFields source)).size ≤
      source.size+2+rest.size+15000*R*(L+1)^3 := by
  intro B
  rw [Frame.subst_size]
  exact (Nat.add_le_add (withSewnFields_size source) (full_size_le B hk oldPins id rest rows widths)).trans (by omega)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRoutingReturn
section
/-! # Routing and delivery arrays at the end of a native history evaluation

The table interpreter reads the reserved profile, computes the history
state once and runs the routing fields on those same wires. Its actual
output words therefore give the physical image at the allocated base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryFrameEncoding VerifierNetwork Packing
open DiagonalResidueRAM RoutingOutputs CellAddressCircuit ParseBatchSort

variable {X Y Z V : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V]
    {active reserve s m n C d k w J A o W : ℕ}

/-- Shared field and row computations appended once to the final history state. -/
noncomputable def terminalEmitter (F : Fields s m n C d k w Z) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z) :=
  ((full F hk old ports rest).select Sum.inl).subst source

/-- A returning concrete geometry evaluation produces all physically addressed
routing outputs and preserves the ordinary frame and lower live inputs. -/
theorem GeometryReturn.routing_image
    (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
    (F : Fields s m n C d k w Z) (hk : k ≤ w) (hw : w ≤ W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o w))
    (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (x : X → Bool) (word : Fin reserve → Bool)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)} :
    let emit := terminalEmitter F hk old ports rest source
    let v := fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j)
    let y := source.eval (Sum.elim (Sum.elim x word) v)
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords history order fit emit x word) es after result →
      Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      Image F old ports y dest (readings result) ∧
      (∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval y (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro emit v y run
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+o))) : result (dest+i.val) =
      DiagonalResidueRAM.word W (value fun j => (full F hk old ports rest).eval y (.inl (i,j))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hw))]
    simpa only [emit,emittedWords,terminalEmitter,VerifierNetwork.Frame.subst_eval,VerifierNetwork.Frame.select_eval,
      v,y,readings] using run.words i
  obtain ⟨image,other⟩ := of_packed_words F hk hw old ports rest y dest result raw
  exact ⟨run.run,run.time,image,other,run.preserved⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingImage
section
/-! # The routed sparse memory image for each accepted original history

The terminal emitter writes cable triples, source and destination offsets, private and
live pairs, and the remaining public output words. The physical prefix produces those
arrays on the very same path that reads the chosen original pack history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator GeometryFrameEncoding
open Shortening.Adaptive Packing Packing.RoutingOutputs DiagonalResidueRAM ParseBatchSort

variable {s m n c d k b j a o : ℕ} {Z : Type*} [Fintype Z]

/-- The full routing word emitter, sharing the single guard already computed by the public
history circuit. Selecting its word wires costs zero gates. -/
noncomputable def routingEmitter (F : CellAddressCircuit.Fields s m n c d k b Z) (hk : k ≤ b)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame Z (Outputs o b)) :
    VerifierNetwork.Frame Z (Fin (m*3+(RoutingOutputs.count m c j a+o)) × Fin b) := (full F hk old ports rest).select Sum.inl

variable {K T reserve W : ℕ} {A : ℕ → Type*} {V G : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
variable {X : Type*} [Fintype X]

set_option maxHeartbeats 950000 in
/-- The row image, exact array of remaining public words, and surviving low-memory data
of every complete native prefix agree with the terminal state of the unique original pack
history. Each true private substitution is counted exactly once at the physical reader. -/
theorem bounded_routing_images (epoch : ∀ i, (Fin K → A i) → ProfileSum (A (i+1)))
    (good : ∀ i, A i → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {v // good 0 v}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A V) (steps : Steps K T V G) (correct : LocalCorrect C (fun i z v => rep i z v.val) steps)
    (bottom : VerifierNetwork.Frame X (V 0)) (x : X → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (widths : ℕ → ℕ) (order : ∀ i, G i ≃ Fin (widths i)) (fit : broadcastWidth K widths T ≤ reserve)
    (F : CellAddressCircuit.Fields s m n c d k b ((X ⊕ Fin reserve) ⊕ V T)) (hk : k ≤ b) (hb : b ≤ W)
    (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V T) (Outputs o b))
    (body : Code) (guesses : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin guesses → Bool) → Memory W → Prop} :
    let hist := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K widths order T
    let ok := validProfile ord fit (fun g => hist.eval (Sum.elim x g) (.inr ()) = true) word
    let emit := routingEmitter F hk old ports rest
    let accepted := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ accepted
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords hist ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : V T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        let v := R g
        let y := Sum.elim (Sum.elim x word) z
        v.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost v.val.1 ≤ time ∧ signedWeight v.val.1 = 1 ∧
        Image F old ports y dest (readings v.val.2.2) ∧
        (∀ i : Fin o, v.val.2.2 (dest+m*3+RoutingOutputs.count m c j a+i.val) = DiagonalResidueRAM.word W
          (value fun t => rest.eval y (.inl (i,t)))) ∧ resident g v.val.2.2 := by
  intro hist ord ok emit accepted E paths
  obtain ⟨exactly,hs⟩ := bounded_history_paths epoch good closed leaf C rep steps correct bottom x base widths order fit
    emit body guesses pub mac bank mem time dest word paths
  refine ⟨exactly,fun q eq => ?_⟩
  obtain ⟨z,represented,R,eff⟩ := hs q eq
  refine ⟨z,represented,R,fun g => ?_⟩
  let y := Sum.elim (Sum.elim x word) z
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+o))) : (R g).val.2.2 (dest+i.val) = DiagonalResidueRAM.word W
      (value fun t => (full F hk old ports rest).eval y (.inl (i,t))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb))]
    simpa only [emit,routingEmitter,Frame.select_eval,y,readings] using (eff g).2.2.2 i
  have img := of_packed_words F hk hb old ports rest y dest (R g).val.2.2 raw
  exact ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,img.1,img.2,paths.memory (R g) g (eff g).1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingOwnedArrays
section
/-! # Native original-box and owned-cell operands following the live placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressPhysical CellAddresses GeometryFrameEncoding
open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA DiagonalResidueRAM ParseBatchSort

variable {D s m n C d k w J A o W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net fit

/-- Every appended field occupies the address read by the original-box and owned-cell
native row producers. The output hypothesis is the remaining word array from export_runs. -/
theorem owned_words (old : Fin J → N.Site) (rest : Frame σ (Outputs o w)) (origin : ℕ) (mz : Memory W)
    (width : w ≤ W) (out : ∀ i : Fin ((C+(J+C))+o), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j)))) :
    let first := (bases origin m C J).livePairs+2*A
    (∀ c : Fin C, readings mz (first+c.val) = guessedSize N cell c+siteSize N cell c aux) ∧
    (∀ i : Fin J, readings mz (first+C+i.val) = siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩) ∧
      ∀ c : Fin C, readings mz (first+C+J+c.val) = guessedSize N cell c := by
  intro first
  have val (i : Fin (C+(J+C))) : readings mz (first+i.val) =
      value (fun j => (privateViews F (siteID ∘ old)).eval x (i,j)) := by
    have raw := out (i.castAdd o)
    simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd] at raw
    have exactWord := (congrArg Fin.val raw).trans
      (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))
    change (mz (first+i.val)).val = _
    have start : first = origin+m*3+count m C J A := by dsimp [first,bases,count]; omega
    rwa [start]
  refine ⟨fun c => ?_,fun i => ?_,fun c => ?_⟩
  · exact (val (c.castAdd (J+C))).trans (privateViews_wires F N cell aux siteID edgeID portID net fit _ c)
  · simpa only [Fin.val_natAdd,Fin.val_castAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (i.castAdd C))).trans (privateViews_site F N cell aux siteID edgeID portID net fit old i)
  · simpa only [Fin.val_natAdd,Nat.add_assoc] using
      (val (Fin.natAdd C (Fin.natAdd J c))).trans (privateViews_internal F N cell aux siteID edgeID portID net fit _ c)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingControls
section
/-! # Publishing the secondary task controls from the geometry advice

Each bit of a length-dependent control word references one of the same two
constant wires already present in the public sewing stage. Thus the allocation
addresses in the controls do not influence the length of the compiled gate
program. The fixed RAM interpreter places the vector immediately after the
owned-cell and original-site views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

/-- Only constant output references depend on the control-word values. -/
noncomputable def controlWords (controls : Fin v → Fin (2^w)) : Frame (σ ⊕ Bool) (Fin v × Fin w) :=
  Frame.initial fun ij => .inr ((numberWords w).symm (controls ij.1) ij.2)

/-- Prefix the caller's remaining results with the control words without adding gates. -/
noncomputable def withControls (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    Frame (σ ⊕ Bool) (Outputs (v+o) w) :=
  rest.withInput.select (Sum.elim
    (fun p => Fin.addCases (fun i => Sum.inl (.inr ((numberWords w).symm (controls i) p.2)))
      (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem withControls_first (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin v) (j : Fin w) :
    (withControls controls rest).eval y (.inl (i.castAdd o,j)) = (controlWords controls).eval y (i,j) := by
  simp [withControls,controlWords]

@[simp] theorem withControls_rest (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin o) (j : Fin w) :
    (withControls controls rest).eval y (.inl (Fin.natAdd v i,j)) = rest.eval y (.inl (i,j)) := by simp [withControls]

@[simp] theorem withControls_valid (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) : (withControls controls rest).eval y (.inr ()) = rest.eval y (.inr ()) := by
  simp [withControls]

@[simp] theorem withControls_size (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    (withControls controls rest).size = rest.size := rfl

/-- The wired reference is interpreted as the exact unsigned length-dependent word. -/
theorem control_value (source : Frame γ σ) (y : γ → Bool) (controls : Fin v → Fin (2^w)) (i : Fin v) :
    value (fun j => (controlWords controls).eval ((withSewnFields source).eval y) (i,j)) = (controls i).val := by
  simp only [controlWords,Frame.initial_eval,withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]
  exact value_encode _

/-- Canonical address for frame 92, after the live placement and the three marker arrays. -/
def controlsBase (origin m C J A : ℕ) := (bases origin m C J).livePairs+2*A+C+J+C

/-- All addressed control words, including the tail capacity, sort directories,
arena starts and field widths, come from the actual geometry output. -/
theorem controls_at (F : Fields s m n C d k w (σ ⊕ Bool)) (source : Frame γ σ) (y : γ → Bool)
    (old : Fin J → Fin s) (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (origin : ℕ) (mz : Memory W) (width : w ≤ W)
    (out : ∀ i : Fin ((C+(J+C))+(v+o)), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old (withControls controls rest)).eval
        ((withSewnFields source).eval y) (.inl (i,j)))) (i : Fin v) :
    readings mz (controlsBase origin m C J A+i.val) = (controls i).val := by
  have raw := out (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_first,
    Fin.val_natAdd,Fin.val_castAdd,control_value] at raw
  have addr : controlsBase origin m C J A+i.val =
      origin+m*3+count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) width)))

open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Fused.B0264

private theorem subst_gates {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a b : Frame Y Z) (source : Frame X Y) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (a.subst source).core.fragment.gates = (b.subst source).core.fragment.gates := by
  simp only [Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem prepend_gates {X : Type*} [Fintype X] {p q w : ℕ} (first : Frame X (Fin p × Fin w))
    (a b : Frame X (Outputs q w)) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (GeometryOutput.prepend first a).core.fragment.gates = (GeometryOutput.prepend first b).core.fragment.gates := by
  simp only [GeometryOutput.prepend,Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,
    Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem compile_gates {X T : Type*} [Fintype X] {o w : ℕ} (a b : Frame X (Outputs o w))
    (pins : X → T ⊕ Bool) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (compile a pins).size = (compile b pins).size := by
  simp only [compile,Frame.circuitSize,CookCircuit.transcriptSize,CircuitBatch.Frame.toCircuit,
    CircuitBatch.Fragment.toCircuit,h]

/-- Allocators may calculate the program size on a dummy control vector, then
publish addresses derived from that size. The actual gate count is identical. -/
theorem compiled_size_controls (F : Fields s m n C d k w (σ ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (rest : Frame (σ ⊕ Bool) (Outputs o w)) (source : Frame γ σ)
    (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (a b : Fin v → Fin (2^w)) :
    (compile ((full F hk old ports (withPrivateViews F old (withControls a rest))).subst (withSewnFields source)) pins).size =
    (compile ((full F hk old ports (withPrivateViews F old (withControls b rest))).subst (withSewnFields source)) pins).size := by
  apply compile_gates
  apply subst_gates
  apply prepend_gates
  apply prepend_gates
  apply prepend_gates
  rfl

/-- The extended length-only packet points field 92 at the addressed control vector.
The other routing fields are supplied by the ordinary routing extension. -/
def controlsExtension (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81) : Word W :=
  if i.val+31 = 92 then word W (controlsBase origin m C J A) else extension other origin m C J i

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

/-- The fixed extended-frame installer places the true control pointer at frame 92. -/
theorem installed_control_pointer (other : Fin 81 → Word W) (origin m C J A head : ℕ) (m0 : Memory W)
    (room : controlsBase origin m C J A < 2^W) :
    readings (ExtendedFrame.installed m0 head (controlsExtension other origin m C J A)) (head+92) =
      controlsBase origin m C J A := by
  have h := ExtendedFrame.installed_at m0 head (controlsExtension other origin m C J A) (61 : Fin 81)
  have val := (congrArg Fin.val h).trans (word_val _ _ room)
  simpa only [readings,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide] using val

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section
/-! # Routing and delivery operands after the native signed pack-history prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM
open private PinClear.read from OAI.Fused.B0325

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- The actual ordinary and extended frame words survive every returning guessed pin
and profile evaluation. The needed address separation follows from the allocated arena. -/
theorem resident_frames {F : Pins.ProcessorFields (arena.operands team slot p).layout} {pub : Arg → Word w} (guess : ℕ → Bool) (base : (pub 0).val = arena.frame)
    (boot : JointHeader.BootHeaderState F f A p pub bits bank saved)
    (resident : ∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) :
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      (∀ i : Fin 81, after ((pub 0).val+31+i.val) = p.extension i) := by
  have clear := (arena_pin_clear arena team slot p).2.1
  have past : arena.frame+112 ≤ arena.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have keep (i : ℕ) (hi : i < 112) : after ((pub 0).val+i) = saved ((pub 0).val+i) := by
    rw [base]
    exact (resident _ ((Nat.add_lt_add_left hi _).trans_le past)).trans (PinClear.read clear guess saved i hi)
  refine ⟨fun i => (keep i.val (by have := i.isLt; omega)).trans (boot.core i),fun i => ?_⟩
  simpa only [Nat.add_assoc] using (keep (31+i.val) (by have := i.isLt; omega)).trans
    (by simpa only [Nat.add_assoc] using boot.extension i)

/-- Install the actual delivery directory parameters in the five unclaimed extension
fields read by the directory setup. The code uses one plus the last of these fields. -/
def directoryFields (old : Fin 81 → Word w) (D : Directory.Layout) (i : Fin 81) : Word w :=
  match i.val+31 with
  | 66 => word w D.entries
  | 67 => word w D.sites
  | 68 => word w D.block
  | 69 => word w D.description
  | 70 => word w (D.fields-1)
  | _ => old i

/-- Exact routing operands and all unrelated extension values after the signed prefix. -/
structure RoutingFrame (head origin edges cells entries live : ℕ) (old : Fin 81 → Word w) (mem : Memory w) : Prop where
  header : Header head origin edges cells entries (readings mem)
  control : readings mem (head+92) = controlsBase origin edges cells entries live
  other (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
    mem (head+31+i.val) = old i

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- The five scalar fields read by the public delivery directory at startup. -/
structure DirectoryHeader (D : Directory.Layout) (head : ℕ) (mem : Memory w) : Prop where
  entries : readings mem (head+66) = D.entries
  sites : readings mem (head+67) = D.sites
  block : readings mem (head+68) = D.block
  description : readings mem (head+69) = D.description
  fields : readings mem (head+70) = D.fields-1

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

/-- Populate the true ordinary routing operands in each team's signed site data before
the chosen reader replaces its packet-owned fields. -/
def routingSites {R r reg a : ℕ} (S : SiteData R r reg 32 w a) (origin edges cells : ℕ) :
    SiteData R r reg 32 w a :=
  {S with publicWords := fun u => core (S.publicWords u) origin edges cells}

/-- The postcondition exposed by every genuine returning chosen profile path. -/
def BootResidence {k : ℕ} {F : Pins.ProcessorFields (arena.operands team slot p).layout}
    (f : BroadcastFrame) (A : AdviceLayout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bits : List Bool) (initial : Memory w) (bank : Bank w) (guess : Fin k → Bool) (after : Memory w) : Prop :=
  ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
    JointHeader.BootHeaderState F f A p pub bits z saved ∧
    ∀ j < arena.next, after j = Pins.preparedMemory (arena.operands team slot p).layout
      (Pins.extendGuess guess) saved (arena.operands team slot p).layout.count j

/-- Attach the physical routing and directory frame to every returning path while
retaining its pin-specific low-memory assertion, sign, cost, and geometry outputs. -/
theorem ProfilePaths.with_routing_directory {k o time dest : ℕ} {mac : TeamOpcode.Macros w 8}
    {F : Pins.ProcessorFields (arena.operands team slot p).layout} {initial : Memory w} {body : Code}
    {words : Fin o → ℕ} {ok : Prop} (other : Arg → Word w) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells live reserve gates outputs width off ell : ℕ)
    (fits : (B).Fits w) (room : controlsBase origin edges cells D.entries live < 2^w)
    (directoryRoom : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell) :
    let pub := (B).bank (core other origin edges cells)
    let source := BootResidence (F := F) (k := k) arena team slot p f A pub mac bits initial bank
    ProfilePaths body k pub mac bank initial ok time dest words source →
    ProfilePaths body k pub mac bank initial ok time dest words (fun guess m => source guess m ∧
      Header arena.frame origin edges cells D.entries (readings m) ∧
      readings m (arena.frame+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D arena.frame m) := by
  intro pub source paths
  apply paths.map_memory
  intro guess mem path
  have original := path
  obtain ⟨trace,z,saved,_,post,resident⟩ := path
  have h := routing_header arena team slot p other (directoryFields old D) origin edges cells D.entries live
    reserve gates outputs width off ell (Pins.extendGuess guess) fits room packed post resident
  exact ⟨original,routing_directory old D h directoryRoom⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
