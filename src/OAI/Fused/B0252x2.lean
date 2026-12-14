-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0240
import OAI.Fused.B0252x0
import OAI.Computability.BorderVNP.CubeLabelDirectoryProgram

-- SOURCE OAI.Computability.BorderVNP.LabelIndexChooserSpace
section
/-! # Static words of the indexed label chooser at every cell and bin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Completed cell decisions alter only cache words and the labels already assigned. -/
theorem Frame.prefix_off (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ)
    (cache : ∀ i < p.Z^2+p.Z, a ≠ p.cacheAddr i) (lab : ∀ j < c, a ≠ p.labels+j) :
    p.prefix z rows m c a = m a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Frame.prefix,Function.update_of_ne (lab c (Nat.lt_succ_self _))]
    unfold Frame.updated
    rw [PassBins.image_off _ _ _ a cache]
    exact ih fun j hj => lab j (Nat.lt_succ_of_lt hj)

private theorem sums_congr (q : Query) (m n : ℕ → ℕ) (es : List Incident)
    (labels : ∀ e ∈ es, m (q.labels+e.other) = n (q.labels+e.other)) : q.sums m es = q.sums n es := by
  have eq : es.map (q.weights m) = es.map (q.weights n) := List.map_congr_left fun e he =>
    by simp only [Query.weights,labels e he]
  simpa only [Query.sums,List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ) =>
    ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)) eq

/-- Numerators are functions only of the incident endpoint labels and the cell's own demand. -/
theorem Frame.incident_congr (p : Frame) (c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (labs : ∀ e ∈ es, m (p.labels+e.other) = n (p.labels+e.other))
    (data : m (p.demands+c) = n (p.demands+c)) :
    p.incident c v i m es = p.incident c v i n es := by
  unfold incident
  split
  · exact sums_congr _ m n es labs
  · rw [data]

end RoutingISA.LabelTrial

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- A cache word always belongs to one of the two allocated bin segments. -/
theorem cache_between (l : Layout) (al : Allocated l) (lab i : ℕ) (hi : i < l.labels^2+l.labels) :
    l.cableMean ≤ (l.trialFrame lab).cacheAddr i ∧ (l.trialFrame lab).cacheAddr i < l.dataMean+l.labels := by
  have sep := al.cableMean
  rw [← pow_two] at sep
  change l.cableMean ≤ (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) ∧ _
  dsimp only [Layout.trialFrame,Frame.cacheAddr]
  split <;> omega

/-- The output label array can be placed before the heads or after the final cache. -/
def LabelSegment (l : Layout) (lab : ℕ) : Prop :=
  lab+l.cells ≤ l.heads ∨ l.dataMean+l.labels ≤ lab

/-- The endpoint label of any real cell is outside the whole bin cache. -/
theorem LabelSegment.off_cache {l : Layout} {lab : ℕ} (placement : LabelSegment l lab)
    (al : Allocated l) {c i : ℕ} (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    lab+c ≠ (l.trialFrame lab).cacheAddr i := by
  have bounds := cache_between l al lab i hi
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  unfold LabelSegment at placement
  omega

/-- Words between the heads and the first cache survive every completed cell. -/
theorem prefix_directory {l : Layout} (al : Allocated l) {lab : ℕ} (placement : LabelSegment l lab)
    (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ) (hc : c ≤ l.cells)
    (lo : l.heads ≤ a) (hi : a < l.cableMean) :
    (l.trialFrame lab).prefix z rows m c a = m a := by
  apply Frame.prefix_off
  · intro i h
    have bounds := cache_between l al lab i h
    omega
  · intro j hj
    change a ≠ lab+j
    have sep := al.cableMean
    unfold LabelSegment at placement
    omega

/-- Public word bounds for the source directory and its cable and demand sums. -/
structure ChooserSpace (l : Layout) (m : ℕ → ℕ) (lab w : ℕ) : Prop where
  /-- The final cache segment fits in the word address space. -/
  endAddr : l.dataMean+l.labels ≤ 2^w
  /-- All label words fit in the same address space. -/
  labelAddr : lab+l.cells ≤ 2^w
  /-- All cable subtotals, scaled by the common denominator, fit. -/
  cableCap : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w
  /-- All scaled demand subtotals fit. -/
  dataCap : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w

/-- Native scan guards and numerators on a partially written bin pass agree with those on
the current prefix. The addresses come from the initialized sparse directory. -/
theorem indexed_pass_space {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (z c v i : ℕ) (commit : Bool)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows a.mem c
    let cur := (p.bins c v t (rows c)).memory commit t i
    p.room w c v i cur (rows c) ∧ p.incident c v i cur (rows c) = p.incident c v i t (rows c) := by
  intro p rows t cur
  have untouched (x : ℕ) (off : ∀ j < i, x ≠ p.cacheAddr j) : cur x = t x := by
    cases commit with
    | false => rfl
    | true => exact (p.bins c v t (rows c)).image_off t i x off
  have prev (x : ℕ) (lo : l.heads ≤ x) (high : x < l.cableMean) : cur x = a.mem x := by
    rw [untouched x (fun j hj eq => by have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)]
    exact prefix_directory al placement z rows a.mem c x hc.le lo high
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  have de := untouched (l.data+c) (fun j hj eq => by
    have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)
  refine ⟨frame_room view al ep cur lab w c v i hz hc hi (prev _ (by omega) (by omega))
    (fun x lo high => prev x (by omega) (by omega)) (prev _ (by omega) (by omega))
    space.endAddr space.labelAddr space.cableCap space.dataCap, p.incident_congr c v i cur t (rows c) ?_ de⟩
  intro e he
  have hb := (incidents_bounded l m ep c le_rfl).1 e he
  exact untouched _ (fun j hj => placement.off_cache al hb (hj.trans hi))

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexChooserFit
section
/-! # Fit of the complete label program on the indexed traffic table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial MeanChoice

/-- At each trial the old cache and both incident subtotals are the scaled means for
the original traffic table. The pinned set and label map can vary with the cell. -/
def IndexedBinMeans (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (lab z : ℕ) (initial : ℕ → ℕ) : Prop :=
  ∀ (c : Fin l.cells) (v : Fin (z+1)),
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows initial c.val
    let b := p.bins c.val v.val t (rows c.val)
    let traffic := fromTables l m ep
    ∃ (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)),
      (∀ j, t (b.addr (binOrdinal z j).val) = cache traffic s x j) ∧
      (∀ j, b.before (binOrdinal z j).val = incidentSum traffic c s x j) ∧
      (∀ j, b.after (binOrdinal z j).val =
        incidentSum traffic c (insert c s) (Function.update x c v) j)

/-- All native cell and bin passes fit the allocated address space and selected word
width. The hypotheses bound only the public layout, raw volumes and mathematical means. -/
theorem indexed_frame_fitted {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w z : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (hz : l.labels = z+1)
    (count : l.labels^2+l.labels < 2^w)
    (cacheCap : totalWidth (fromTables l m ep)*(z+1)^2 < 2^w)
    (scoreCap : 2*(z+1)^6*(totalWidth (fromTables l m ep))^2 < 2^w)
    (model : IndexedBinMeans l m ep lab z a.mem) :
    (l.trialFrame lab).Fitted w z (fun j => incidents (cableAt l m) j l.cableCount) a.mem := by
  let p := l.trialFrame lab
  let rows j := incidents (cableAt l m) j l.cableCount
  have labels := space.labelAddr
  have sep : p.cables+p.Z^2 ≤ p.data := by simpa only [p,Layout.trialFrame,pow_two] using al.cableMean
  have both (c : Fin l.cells) (v : Fin (z+1)) (change : Bool) :
      PassRoom p w c.val v.val (p.prefix z rows a.mem c.val) (rows c.val) change := by
    have src (i : ℕ) (hi : i < p.Z^2+p.Z) :=
      indexed_pass_space view al ep placement space z c.val v.val i change
        (hz ▸ Nat.zero_lt_succ _) c.isLt hi
    refine ⟨fun i hi => (src i hi).1,fun i hi => (src i hi).2,?_⟩
    intro i hi
    let t := p.prefix z rows a.mem c.val
    let b := p.bins c.val v.val t (rows c.val)
    obtain ⟨s,x,means,old,new⟩ := model c v
    have small : i < (z+1)^2+(z+1) := by simpa only [p,Layout.trialFrame,hz] using hi
    cases change
    · exact trial_fits (fromTables l m ep) s x c v b t means new 0
        (by simpa only [Nat.zero_add] using scoreCap) i small
    · exact commit_fits (fromTables l m ep) s x c v b t means old new cacheCap i 0 small
        fun j hj eq => (Nat.ne_of_gt hj) (p.cacheAddr_injective sep eq)
  refine ⟨hz,count,fun c hc => ?_,fun _ hc _ hi => placement.off_cache al hc hi,?_,?_⟩
  · change lab+c < 2^w
    change c < l.cells at hc
    omega
  · intro c hc v
    exact both ⟨c,hc⟩ v false
  · intro c hc
    exact both ⟨c,hc⟩ (p.winner z c (p.prefix z rows a.mem c) (rows c)) true

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelResources
section
/-! # A common word envelope for initialization and all public label trials -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Cube.MeanChoice TeamScales Filter

/-- Aggregate compressed widths before self-cables are absorbed. -/
def inputWidth (l : Layout) (m : ℕ → ℕ) := sumWidth (Cable.width ∘ cableAt l m) l.cableCount +
  sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount

/-- Dropping absorbed self-cables only decreases the volume used by the chooser. -/
theorem totalWidth_le_inputWidth (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) ≤ inputWidth l m := by
  rw [totalWidth_tables]
  exact Nat.add_le_add_right (sumWidth_le le_rfl fun _ _ => by
    simp only [Function.comp_apply, liveWidth]; split <;> omega) _

/-- A single polynomial bound covers the number of bins, each incident sum, and
the entire accumulated trial score, also for empty source arrays. -/
def wordEnvelope (Z volume : ℕ) := 4*(volume+1)^2*(Z+1)^6

/-- Numerical capacities required by the row and cache proof. -/
theorem wordCaps (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) :
    l.labels^2+l.labels < 2^w ∧
    sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w ∧
    sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w ∧
    totalWidth (fromTables l m ep)*l.labels^2 < 2^w ∧
    2*l.labels^6*(totalWidth (fromTables l m ep))^2 < 2^w := by
  let D := inputWidth l m
  let Z := l.labels
  have hz : Z^2 ≤ (Z+1)^6 := (Nat.pow_le_pow_left (Nat.le_succ Z) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D ≤ (D+1)^2 := (Nat.le_succ D).trans (Nat.le_self_pow (by decide) _)
  have hC : sumWidth (Cable.width ∘ cableAt l m) l.cableCount ≤ D := Nat.le_add_right ..
  have hD : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount ≤ D := Nat.le_add_left ..
  have hL : totalWidth (fromTables l m ep) ≤ D := totalWidth_le_inputWidth l m ep
  have hscaled : D*Z^2 < 2^w := calc
    _ ≤ (D+1)^2*(Z+1)^6 := Nat.mul_le_mul hd hz
    _ ≤ 4*(D+1)^2*(Z+1)^6 := by gcongr; exact Nat.le_mul_of_pos_left _ (by decide)
    _ < _ := cap
  refine ⟨?_,(Nat.mul_le_mul_right _ hC).trans_lt hscaled,
    (Nat.mul_le_mul_right _ hD).trans_lt hscaled,(Nat.mul_le_mul_right _ hL).trans_lt hscaled,?_⟩
  · have base : Z^2+Z ≤ (Z+1)^2 := by nlinarith
    have hs : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ((base.trans hs).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(D+1)^2))).trans_lt cap
  · have bound : 2*Z^6*(totalWidth (fromTables l m ep))^2 ≤ 4*(D+1)^2*(Z+1)^6 := calc
      _ ≤ 4*(Z+1)^6*(D+1)^2 := by gcongr <;> omega
      _ = _ := by ring
    exact bound.trans_lt cap

/-- The common envelope also covers the constructor's raw, unscaled and
single-label-scaled input volumes. -/
theorem Fits.of_envelope (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (w : ℕ)
    (hz : 0 < l.labels) (addresses : l.dataMean+l.labels ≤ 2^w)
    (cap : wordEnvelope l.labels (inputWidth l m) < 2^w) : Fits l w m := by
  obtain ⟨_,cab,dat,_,_⟩ := wordCaps l m ep w cap
  have pos : 0 < l.labels^2 := pow_pos hz 2
  refine ⟨addresses,(Nat.le_mul_of_pos_right _ pos).trans_lt cab,
    (Nat.le_mul_of_pos_right _ pos).trans_lt dat,?_⟩
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans_lt dat

/-- For the paper's alphabet and traffic volume, the complete word envelope and all
polynomial base addresses fit one team word, uniformly in the number of processors. -/
theorem eventually_envelope {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (B d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base volume : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d → volume ≤ B*(exterior ξ r n*R+1) →
    base + wordEnvelope (labelCount α a n) volume < 2^w := by
  filter_upwards [eventually_label_word hα a small hξ (4*(B+1)^2) d] with n bound
  intro r R w base volume hr hR hw hb hv
  let W := exterior ξ r n * R
  have hvol : volume+1 ≤ (B+1)*(W+1) := by change volume ≤ B*(W+1) at hv; rw [Nat.add_mul]; omega
  apply lt_of_le_of_lt _ (bound r R w base hr hR hw hb)
  apply Nat.add_le_add_left
  unfold wordEnvelope
  rw [show 4*(B+1)^2*(W+1)^2 = 4*((B+1)*(W+1))^2 by ring]
  gcongr

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelDirectoryTicks
section
/-! # Sparse end-to-end cost of constructing and traversing the label directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Adding a live oriented cable increases the degree only at its two endpoints. -/
theorem Cable.prepend_length (e : Cable) (c : ℕ) (xs : List Incident) :
    (e.prepend c xs).length ≤ xs.length + (if c=e.src then 1 else 0) + (if c=e.dst then 1 else 0) := by
  unfold Cable.prepend
  split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- The total number of linked visits across the cells is at most twice the number
of physical cable descriptors, even with parallel cables and absorbed rows. -/
theorem incidence_count_le (rows : ℕ → Cable) (cells n : ℕ) :
    (∑ c ∈ range cells, (incidents rows c n).length) ≤ 2*n := by
  induction n with
  | zero => simp [incidents]
  | succ i ih =>
    have h := sum_le_sum (s := range cells) (fun c _ => (rows i).prepend_length c (incidents rows c i))
    change (∑ c ∈ range cells, ((rows i).prepend c (incidents rows c i)).length) ≤ _
    apply h.trans
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_range]
    split_ifs <;> omega

/-- Total cost of the fixed initializer followed by all candidate and commit passes. -/
def directoryTicks (l : Layout) (z : ℕ) (m : ℕ → ℕ) :=
  initTicks l + assignmentTicks RoutingISA.LabelTrial.setup.slots z l.cells
    (fun c => (directoryRows l m c).length)

/-- The complete machine is linear in the actual cell and descriptor counts and
uses a cubic factor in the number of labels. -/
theorem directoryTicks_le (l : Layout) (m : ℕ → ℕ) (z : ℕ) (hz : l.labels = z+1) :
    directoryTicks l z m ≤ 600*(1+l.cells+l.cableCount+l.deliveryCount)*(l.labels+1)^3 := by
  let n := 1+l.cells+l.cableCount+l.deliveryCount
  let k := (l.labels+1)^3
  have pos : 0 < n := by dsimp [n]; omega
  have one : 0 < k := by dsimp [k]; positivity
  have sq : l.labels^2 ≤ k := by
    dsimp [k]
    nlinarith only [Nat.zero_le (l.labels^3), Nat.zero_le (l.labels^2), Nat.zero_le l.labels]
  have count : (∑ c ∈ range l.cells, (directoryRows l m c).length) ≤ 2*l.cableCount :=
    incidence_count_le _ _ _
  have scan := assignmentTicks_le (setupSlots := RoutingISA.LabelTrial.setup.slots) (by decide) z l.cells
    (fun c => (directoryRows l m c).length)
  rw [← hz] at scan
  have nn := Nat.le_mul_of_pos_right n one
  have kk := Nat.le_mul_of_pos_left k pos
  have init := initTicks_le l
  have a : initTicks l ≤ 126*(n*k) := by have hn : n = 1+l.cells+l.cableCount+l.deliveryCount := rfl; omega
  have c : 1+l.cells+(∑ i ∈ range l.cells, (directoryRows l m i).length) ≤ 2*n := by dsimp [n]; omega
  have b := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 200 c))
  change directoryTicks l z m ≤ 600*n*k
  unfold directoryTicks
  calc
    _ ≤ 126*(n*k)+(200*(2*n))*k := Nat.add_le_add a (scan.trans b)
    _ = 526*(n*k) := by ring
    _ ≤ 600*n*k := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

/-- The physical rate obeys the manuscript's scan envelope for sparse descriptor counts. -/
theorem directoryTicks_le_envelope (l : Layout) (m : ℕ → ℕ) (z B degree : ℕ) (hz : l.labels = z+1)
    (counts : 1+l.cells+l.cableCount+l.deliveryCount ≤ B*(l.cells+1)*(degree+1)) :
    directoryTicks l z m ≤ MeanChoice.scanEnvelope (600*B) l.cells degree l.labels := by
  apply (directoryTicks_le l m z hz).trans
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 counts)
    (Nat.pow_le_pow_right (show 0 < l.labels+1 by omega) (show 3 ≤ 6 by decide))
  simpa only [MeanChoice.scanEnvelope,Nat.mul_assoc] using h

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end
