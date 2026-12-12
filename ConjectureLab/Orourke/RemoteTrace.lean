module

public import ConjectureLab.Orourke.RemoteHomothety

/-!
# Exact rotation and phase traces from the closed finite tests

Keep both the signed quaternion and a scalar in [0,1]. An intermediate
phase requires both slab tests. This compact parameter space records a
transfer even when the two legal sets meet at just one rotation.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Filter Topology RemoteGrid RemoteNormalization

noncomputable section

/-- Retain the component of the entrance at each tolerance. The exit
need not be a fixed point as the tolerance decreases. -/
theorem nested_reach {X : Type*} [TopologicalSpace X] [T4Space X]
    (F G : ℕ → Set X) (x : X) (cf : ∀ i, IsCompact (F i)) (cg : ∀ i, IsClosed (G i))
    (sf : ∀ i, F (i+1) ⊆ F i) (sg : ∀ i, G (i+1) ⊆ G i)
    (h : ∀ i, ∃ T, IsPreconnected T ∧ T ⊆ F i ∧ x ∈ T ∧ (T ∩ G i).Nonempty) :
    ∃ C, IsCompact C ∧ IsConnected C ∧ C ⊆ ⋂ i, F i ∧ x ∈ C ∧ (C ∩ ⋂ i, G i).Nonempty := by
  let D (i : ℕ) := connectedComponentIn (F i) x
  have below (i : ℕ) : D i ⊆ F i := connectedComponentIn_subset _ _
  have start (i : ℕ) : x ∈ F i := by
    obtain ⟨_,_,sub,hx,_⟩ := h i
    exact sub hx
  have cd (i : ℕ) : IsCompact (D i) := by
    let _ : CompactSpace (F i) := isCompact_iff_compactSpace.mp (cf i)
    unfold D
    rw [connectedComponentIn_eq_image (start i)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have sd (i : ℕ) : D (i+1) ⊆ D i := connectedComponentIn_mono x (sf i)
  have ck (i : ℕ) : IsConnected (D i) := isConnected_connectedComponentIn_iff.mpr (start i)
  have terminal (i : ℕ) : (D i ∩ G i).Nonempty := by
    obtain ⟨T,ht,sub,hx,y,hy,hg⟩ := h i
    exact ⟨y,ht.subset_connectedComponentIn hx sub hy,hg⟩
  have cc : IsCompact (⋂ i, D i) := (cd 0).of_isClosed_subset
    (isClosed_iInter (fun i => (cd i).isClosed)) (iInter_subset D 0)
  refine ⟨_,cc,nested_connected D sd cd ck,iInter_mono below,
    mem_iInter.mpr (fun i => mem_connectedComponentIn (start i)),?_⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => D i ∩ G i) (fun i => inter_subset_inter (sd i) (sg i)) terminal
    ((cd 0).inter_right (cg 0)) (fun i => (cd i).isClosed.inter (cg i))
  exact ⟨y,mem_iInter.mpr (fun i => (mem_iInter.mp hy i).1),
    mem_iInter.mpr (fun i => (mem_iInter.mp hy i).2)⟩

lemma face_compact : IsCompact face := by
  have eq : face = ⋃ j : Facet 1, facetCell j := Subset.antisymm
    (fun q h => mem_iUnion.mpr (facet_cover (by decide) q h))
    (iUnion_subset (fun j => facet_inside (by decide) j))
  rw [eq]
  exact isCompact_iUnion (fun _ => isCompact_Icc)

variable {X : Type*} [TopologicalSpace X]

lemma closed_all {I : Type*} {f : X → I → Prop}
    (h : ∀ i, IsClosed {x | f x i}) : IsClosed {x | ∀ i, f x i} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

variable {B : Set P} {q : X → Q} {w : X → ℝ}

set_option maxHeartbeats 1200000 in
lemma rotated_point (hq : Continuous q) (i : Fin 3) (p : P) :
    Continuous (fun x => rot (q x) p i) :=
  Continuous.comp (f:=fun x => (q x,p)) (g:=fun z : Q × P => rot z.1 z.2 i)
    (coord_cont i) (hq.prodMk continuous_const)

lemma closed_diff (hq : Continuous q) (hw : Continuous w) (i : Fin 3) (p r : P) :
    IsClosed {x | rot (q x) p i - rot (q x) r i ≤ w x} :=
  isClosed_le ((rotated_point hq i p).sub (rotated_point hq i r)) hw

lemma closed_label (B : Set P) (l : Bool) (hq : Continuous q) (hw : Continuous w) :
    IsClosed {x | accepts l (w x) (q x) (pts B)} := by
  cases l
  · change IsClosed {x | Lower _ _ _ _}
    simp only [Lower,ofPred_and]
    apply IsClosed.inter
    · exact closed_all (fun i => closed_all (fun j => closed_diff hq hw 2 (pts B i) (pts B j)))
    refine closed_all (fun i => closed_all (fun j => closed_all (fun k => ?_)))
    rw [ofPred_or]
    exact (closed_diff hq hw 0 _ _).union (closed_diff hq hw 1 _ _)
  · change IsClosed {x | Upper _ _ _ _}
    simp only [Upper,ofPred_and]
    apply IsClosed.inter
    · exact closed_all (fun i => closed_all (fun j => closed_diff hq hw 0 (pts B i) (pts B j)))
    refine closed_all (fun i => closed_all (fun j => closed_all (fun k => ?_)))
    rw [ofPred_or]
    exact (closed_diff hq hw 2 _ _).union (closed_diff hq hw 1 _ _)

abbrev Frame := Q × ℝ

def startFrame : Frame := (north,0)

def region (B : Set P) (w : ℝ) : Set Frame :=
  {x | x ∈ face ×ˢ Icc 0 1 ∧ (x.2 = 1 ∨ accepts false w x.1 (pts B)) ∧
    (x.2 = 0 ∨ accepts true w x.1 (pts B))}

def finish (B : Set P) (w : ℝ) : Set Frame :=
  {x | x.2 = 1 ∧ tall w x.1 (pts B)}

variable {u : X → Frame}

lemma closed_region (B : Set P) (hu : Continuous u) (hw : Continuous w) :
    IsClosed {x | u x ∈ region B (w x)} := by
  simp only [region,ofPred_and,ofPred_or]
  exact ((face_compact.prod isCompact_Icc).isClosed.preimage hu).inter
    (((isClosed_eq hu.snd continuous_const).union (closed_label B false hu.fst hw)).inter
      ((isClosed_eq hu.snd continuous_const).union (closed_label B true hu.fst hw)))

lemma closed_finish (B : Set P) (hu : Continuous u) (hw : Continuous w) :
    IsClosed {x | u x ∈ finish B (w x)} := by
  simp only [finish,ofPred_and]
  exact (isClosed_eq hu.snd continuous_const).inter
    (closed_all (fun i => closed_all (fun j => closed_diff hu.fst hw 1 (pts B i) (pts B j))))

lemma compact_region (B : Set P) (w : ℝ) : IsCompact (region B w) :=
  (face_compact.prod isCompact_Icc).of_isClosed_subset
    (closed_region B continuous_id continuous_const) (fun _ h => h.1)

lemma widen {a b : ℝ} (h : a ≤ b) {v : Q} (l : Bool) :
    accepts l a v (pts B) → accepts l b v (pts B) := by
  cases l <;> rintro ⟨hs,hg⟩ <;>
    exact ⟨fun i j => (hs i j).trans h,fun i j k =>
      (hg i j k).imp (fun t => t.trans h) (fun t => t.trans h)⟩

lemma region_mono (B : Set P) {a b : ℝ} (h : a ≤ b) : region B a ⊆ region B b :=
  fun _ hx => ⟨hx.1,hx.2.1.imp_right (widen h false),hx.2.2.imp_right (widen h true)⟩

lemma finish_mono (B : Set P) {a b : ℝ} (h : a ≤ b) : finish B a ⊆ finish B b :=
  fun _ hx => ⟨hx.1,fun i j => (hx.2 i j).trans h⟩

def frameOf (B : Set P) (g : Pose) : Frame :=
  (g.1,phase 7 (Real.sqrt 33) (low B g))

lemma frame_cont (hc : IsCompact B) : Continuous (frameOf B) := by
  have h : Continuous (fun g => phase 7 (Real.sqrt 33) (low B g)) :=
    continuous_const.max (continuous_const.min (((low_cont hc).sub continuous_const).div_const _))
  exact continuous_fst.prodMk h

private lemma gap7 : Real.sqrt 33 < 7 := gap_length (by norm_num)

lemma frame_region (hc : IsCompact B) (he : B.Nonempty) (hd : diameterSqLE B 33)
    {g : Pose} (hg : g ∈ settings 7 B) : frameOf B g ∈ region B 1 := by
  refine ⟨⟨hg.1,phase_bounds _ _ _⟩,?_,?_⟩
  · by_cases h : ∀ p ∈ B, world g p 2 ≤ 1
    · exact Or.inr (of_lower hg h)
    push Not at h
    obtain ⟨p,hp,hz⟩ := h
    have hy := (hg.2 p hp).2.2.2.2.2.resolve_right (not_le.mpr hz)
    exact Or.inl (phase_exit gap7 (y_width hc he hd hg.1)
      (hy.trans (height_bounds hc hp g).2))
  · by_cases h : ∀ p ∈ B, 0 ≤ world g p 0
    · exact Or.inr (of_upper hg h)
    push Not at h
    obtain ⟨p,hp,hx⟩ := h
    have hy := (hg.2 p hp).2.2.2.2.1.resolve_left (not_le.mpr hx)
    exact Or.inl (phase_entry gap7 ((height_bounds hc hp g).1.trans hy))

def connects (B : Set P) (w : ℝ) : Prop :=
  ∃ T, IsPreconnected T ∧ T ⊆ region B w ∧ startFrame ∈ T ∧ (T ∩ finish B w).Nonempty

theorem path_of_moves (hc : IsCompact B) (hb : IsConnected B) (hm : moves 7 B) :
    ∃ x ∈ finish B 1, JoinedIn (region B 1) startFrame x := by
  have hd := diameter_bound hc hb (by norm_num : (6:ℝ) ≤ 7) hm
  obtain ⟨p,hp⟩ := hb.nonempty
  obtain ⟨a,b,ha,hb',hw⟩ := hm
  have ht : b ∈ settings 7 B := by simpa using hw.somePath_mem 1
  have en : frameOf B a = startFrame := Prod.ext ha.1 (phase_entry gap7
    ((height_bounds hc hp a).1.trans (ha.2 p hp).2.1))
  have ex : frameOf B b ∈ finish B 1 := by
    refine ⟨phase_exit gap7 (y_width hc hb.nonempty hd ht.1)
      ((hb' p hp).2.trans (height_bounds hc hp b).2),?_⟩
    have hex : exitArm B b := by
      intro v hv
      refine ⟨(hb' v hv).1,?_⟩
      change 8 ≤ world b v 1
      exact (by norm_num : (8:ℝ) ≤ 7+1).trans (hb' v hv).2
    exact (end_tests ht hex).2
  refine ⟨_,ex,?_⟩
  rw [← en]
  refine (hw.map (frame_cont hc).continuousOn).mono ?_
  rintro _ ⟨v,hv,rfl⟩
  exact frame_region hc hb.nonempty hd hv

theorem frames_of_moves (hc : IsCompact B) (hb : IsConnected B) (hm : moves 7 B) :
    connects B 1 := by
  obtain ⟨x,hx,hw⟩ := path_of_moves hc hb hm
  refine ⟨range hw.somePath,isPreconnected_range hw.somePath.continuous,?_,
    ⟨0,hw.somePath.source⟩,x,⟨1,hw.somePath.target⟩,hx⟩
  rintro _ ⟨t,rfl⟩
  exact hw.somePath_mem t

/-- At unit width on an inverse copy, test the images of the
original points and clear the common positive denominator. -/
lemma undo_scale (B : Set P) (q : Q) {d : ℝ} (hd : 0 < d) :
    (∀ l, accepts l 1 q (pts (copyAt d⁻¹ B)) → accepts l d q (pts B)) ∧
      (tall 1 q (pts (copyAt d⁻¹ B)) → tall d q (pts B)) := by
  let f : B → copyAt d⁻¹ B := fun p => ⟨d⁻¹ • p.val,p.val,p.property,rfl⟩
  have cmp (k : Fin 3) (i j : B)
      (h : rot q (f i) k - rot q (f j) k ≤ 1) : rot q i k - rot q j k ≤ d := by
    change rot q (d⁻¹ • i.val) k - rot q (d⁻¹ • j.val) k ≤ 1 at h
    rw [rot_smul,rot_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_sub,inv_mul_le_iff₀ hd,mul_one] at h
    exact h
  refine ⟨?_,fun h i j => cmp 1 i j (h _ _)⟩
  rintro (_|_) ⟨hs,hg⟩
  · exact ⟨fun i j => cmp 2 i j (hs _ _),fun i j k =>
      (hg (f i) (f j) (f k)).imp (cmp 0 j i) (cmp 1 i k)⟩
  · exact ⟨fun i j => cmp 0 i j (hs _ _),fun i j k =>
      (hg (f i) (f j) (f k)).imp (cmp 2 i j) (cmp 1 k i)⟩

theorem frames_of_copy (hc : IsCompact B) (hb : IsConnected B) {d : ℝ} (hd : 0 < d)
    (hm : moves 7 (copyAt d⁻¹ B)) : connects B d := by
  have hf : Continuous (fun p : P => d⁻¹ • p) := by fun_prop
  obtain ⟨T,ht,sub,hs,p,hp,hf'⟩ :=
    frames_of_moves (hc.image hf) (hb.image _ hf.continuousOn) hm
  refine ⟨T,ht,?_,hs,p,hp,hf'.1,(undo_scale B _ hd).2 hf'.2⟩
  intro x hx
  have h := sub hx
  have a := (undo_scale B x.1 hd).1
  exact ⟨h.1,h.2.1.imp_right (a false),h.2.2.imp_right (a true)⟩

def hasTrace (B : Set P) : Prop :=
  ∃ T, IsCompact T ∧ IsConnected T ∧ T ⊆ region B 1 ∧
    startFrame ∈ T ∧ (T ∩ finish B 1).Nonempty

lemma trace_limit (hc : IsCompact B) (hb : IsConnected B)
    (all : ∀ r : ℝ, 0 < r → r < 1 → moves 7 (copyAt r B)) : hasTrace B := by
  let w : ℕ → ℝ := fun i => 1 + 1 / 2^i
  have above (i : ℕ) : 1 < w i := lt_add_of_pos_right _ (by positivity)
  have smaller (i : ℕ) : w (i+1) ≤ w i := by
    unfold w
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0:ℝ) < 2) i]
  have hw : Tendsto w atTop (𝓝 1) := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add h
  have paths (i : ℕ) : connects B (w i) := by
    have pos := zero_lt_one.trans (above i)
    exact frames_of_copy hc hb pos (all _ (inv_pos.mpr pos) (inv_lt_one_of_one_lt₀ (above i)))
  obtain ⟨T,ct,kt,st,ht,x,hx,hf⟩ :=
    nested_reach (fun i => region B (w i)) (fun i => finish B (w i)) startFrame
      (fun _ => compact_region _ _) (fun _ => closed_finish B continuous_id continuous_const)
      (fun i => region_mono B (smaller i)) (fun i => finish_mono B (smaller i)) paths
  refine ⟨T,ct,kt,?_,ht,x,hx,?_⟩
  · intro p hp
    exact (closed_region B (continuous_const (y:=p)) continuous_id).mem_of_tendsto hw
      (Eventually.of_forall (mem_iInter.mp (st hp)))
  · exact (closed_finish B (continuous_const (y:=x)) continuous_id).mem_of_tendsto hw
      (Eventually.of_forall (mem_iInter.mp hf))

/-- A compact phase trace suffices for every closed-grid test. -/
theorem trace_passes (hi : B ⊆ box) (hb : IsConnected B) (ht : hasTrace B)
    {n : ℕ} (hn : 0 < n) : accepted hn ((material hn).occupied B) := by
  obtain ⟨T,_,kt,sub,hs,t,ht,he⟩ := ht
  have hl : accepts false 1 north (pts B) := (sub hs).2.1.resolve_left zero_ne_one
  have hu : accepts true 1 t.1 (pts B) :=
    (sub ht).2.2.resolve_left (fun h => one_ne_zero (he.1.symm.trans h))
  refine encode_trace (material hn) (orientations hn) hi hb
    (kt.isPreconnected.image Prod.fst continuous_fst.continuousOn) ?_ ?_
    ⟨startFrame,hs,rfl⟩ hl ⟨t,ht,rfl⟩ hu he.2
  · rintro _ ⟨x,hx,rfl⟩
    exact (sub hx).1.1
  · rintro _ ⟨x,hx,rfl⟩
    rcases (sub hx).2.1 with h|h
    · exact ⟨true,(sub hx).2.2.resolve_left (fun e => one_ne_zero (h.symm.trans e))⟩
    · exact ⟨false,h⟩

theorem passes_copy (hi : B ⊆ box) {n : ℕ} (hn : 0 < n)
    (h : accepted hn ((material hn).occupied B)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ ratio n)
    {M : ℝ} (hM : 6 ≤ M) : moves M (copyAt r B) := by
  let s := (material hn).occupied B
  have hc := (material hn).solid_compact s
  have hb := (material hn).solid_connected h.1
  have hd := decode (material hn) (orientations hn) hn h
  have hm := change_length hc hb (by norm_num : (6:ℝ) ≤ 7) hM ((seven _).mpr hd.weaken)
  have hp : 0 < ratio n := by unfold ratio; positivity
  refine smaller ?_ (contraction_moves hc hb hM (div_nonneg hr hp.le) ((div_le_one hp).mpr hr') hm)
  rintro _ ⟨p,hp',rfl⟩
  refine ⟨ratio n • p,⟨p,(material hn).body_covered hi hp',rfl⟩,?_⟩
  change (r / ratio n) • ratio n • p = r • p
  rw [smul_smul,div_mul_cancel₀ _ hp.ne']

theorem trace_iff_tests (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) :
    hasTrace B ↔ ∀ k, accepted (level_pos k) ((material (level_pos k)).occupied B) := by
  refine ⟨fun h k => trace_passes hi hb h (level_pos k),fun ht => trace_limit hc hb ?_⟩
  intro r hr hr'
  obtain ⟨k,hk⟩ := ratio_exists hr'
  exact passes_copy hi _ (ht k) hr.le hk (by norm_num)

theorem trace_iff_copies (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) :
    hasTrace B ↔ ∀ r : ℝ, 0 < r → r < 1 → ∀ M : ℝ, 6 ≤ M → moves M (copyAt r B) := by
  refine ⟨?_,fun h => trace_limit hc hb (fun r hr hr' => h r hr hr' 7 (by norm_num))⟩
  intro h r hr hr' M hM
  obtain ⟨k,hk⟩ := ratio_exists hr'
  exact passes_copy hi _ (trace_passes hi hb h (level_pos k)) hr.le hk hM

theorem trace_upper (hi : B ⊆ box) (hc : IsCompact B) (hb : IsConnected B) (ht : hasTrace B) :
    vol B ≤ 6 - ∑' k, Discrete.summand k := by
  rw [← series_value]
  apply ge_of_tendsto' upper_limit
  intro i
  have hn := level_pos i
  have h := le_best (material hn) (orientations hn) ((trace_iff_tests hi hc hb).mp ht i)
  have sub : vol B ≤ vol ((material hn).raw ((material hn).occupied B)) :=
    ENNReal.toReal_mono ((material hn).raw_compact _).measure_ne_top
      (MeasureTheory.measure_mono ((material hn).body_covered hi))
  rw [cover_vol hn] at sub
  exact sub.trans (by
    simp only [outer,A,countAt,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

def traceVolumes : Set ℝ :=
  {v | ∃ B, B ⊆ box ∧ IsCompact B ∧ IsConnected B ∧ hasTrace B ∧ vol B = v}

theorem core_trace (f : (i : ℕ) → Stage i) (hf : ∀ i, Refines (f i) (f (i+1))) :
    hasTrace (core f) := trace_limit (core_compact f) (core_connected f hf)
  (fun _ hr hr' => core_moves f hr.le hr' (by norm_num))

theorem trace_maximum : IsGreatest traceVolumes (6 - ∑' k, Discrete.summand k) := by
  obtain ⟨f,hf⟩ := branch
  refine ⟨⟨_,core_inside f,core_compact f,core_connected f hf,core_trace f hf,
    (core_volume f hf).trans series_value⟩,?_⟩
  rintro _ ⟨B,hi,hc,hb,ht,rfl⟩
  exact trace_upper hi hc hb ht

end
end OrourkeSofa.Remote.Limit
