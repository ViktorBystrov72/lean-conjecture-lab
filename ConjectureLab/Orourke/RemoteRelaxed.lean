module

public import ConjectureLab.Orourke.RemoteCompactLift

/-!
# The relaxed maximum without an initial frame or diameter assumption

On a compact connected pose set a single continuous scalar forces a
diagonal chord or a high contact before reaching the last elbow. This
gives the initial box bound. The rotation and phase tests then apply.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set RemoteNormalization RemoteGrid

noncomputable section

variable {B : Set P} {M : ℝ} {p r : P} {g : Pose}

lemma forced (hc : IsCompact B) (hM : 6 ≤ M) (hm : continuum M B)
    (hp : p ∈ B) (hr : r ∈ B) (hw : brackets B p r) (hd : 33 < sqDist p r) :
    ∃ v ∈ settings M B, sweepY p r v ≤ forwardX p r v ∧ high B v ≤ 13/2 ∧
      (sweepY p r v = forwardX p r v ∨ high B v = 13/2) := by
  obtain ⟨a,b,ha,hb,h⟩ := hm
  have hn := entry_narrow h.left ha
  have hl := long_start hn hp hr (hw r hr).1 hd
  let f := fun v => max (sweepY p r v - forwardX p r v) (high B v - 13/2)
  have cf : Continuous f := by
    have cx : Continuous (forwardX p r) := (pose_coord r 0).sub (pose_coord p 0)
    have cy : Continuous (sweepY p r) := ((pose_coord r 1).sub (pose_coord p 1)).abs
    exact (cy.sub cx).max ((high_cont hc).sub continuous_const)
  have fa : f a ≤ 0 := by
    refine max_le (sub_nonpos.mpr ?_) (sub_nonpos.mpr ?_)
    · simp only [sweepY,forwardX,initial_position ha,add_sub_add_right_eq_sub]
      exact (hn r hr p hp).1.trans (by linarith)
    obtain ⟨x,hx,ex⟩ := high_point hc ⟨p,hp⟩ a
    rw [← ex]
    exact (show world a x 1 ≤ 1 from (ha.2 x hx).2.1).trans (by norm_num)
  have fb : 0 ≤ f b := le_max_of_le_right (sub_nonneg.mpr
    ((by linarith : (13:ℝ)/2 ≤ M+1).trans ((hb p hp).2.trans (height_bounds hc hp b).2)))
  obtain ⟨T,_,kt,sub,ea,eb⟩ := h
  obtain ⟨v,hv,e⟩ := kt.2.intermediate_value ea eb cf.continuousOn ⟨fa,fb⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp e.le
  refine ⟨v,sub hv,sub_nonpos.mp h₁,sub_nonpos.mp h₂,?_⟩
  rcases le_max_iff.mp e.ge with hh|hh
  · exact Or.inl (sub_eq_zero.mp (le_antisymm h₁ hh))
  · exact Or.inr (sub_eq_zero.mp (le_antisymm h₂ hh))

theorem continuum_chord (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M)
    (hm : continuum M B) (hp : p ∈ B) (hr : r ∈ B) (hw : brackets B p r) :
    sqDist p r ≤ 33 := by
  by_contra! hd
  obtain ⟨v,hv,hy,hh,evt⟩ := forced hc hM hm hp hr hw hd
  obtain ⟨_,_,ha,_,ht⟩ := hm
  have hn := entry_narrow ht.left ha
  have hl := long_start hn hp hr (hw r hr).1 hd
  have z (x : P) (hx : x ∈ B) : world v x 2 ∈ Icc (0:ℝ) 1 :=
    ⟨(hv.2 x hx).2.2.2.1,(hv.2 x hx).2.2.2.2.2.resolve_left
      (by linarith [(height_bounds hc hx v).2])⟩
  have hz : |world v r 2 - world v p 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(z p hp).2,(z r hr).1],by linarith [(z p hp).1,(z r hr).2]⟩
  have hdv : 33 < sqDist (world v p) (world v r) := by rwa [rigid hv.1]
  have hx := large_forward hdv hz hy
  have px : world v p 0 < 0 := by linarith [(hv.2 r hr).1]
  have py := (hv.2 p hp).2.2.2.2.1.resolve_left (not_le.mpr px)
  have line := world_near hn hp hr hw (by linarith) hv.1
  unfold sweepY forwardX at hy evt
  rcases evt with e|e
  · have pos : 0 ≤ world v r 1 - world v p 1 := by
      by_contra! neg
      rw [abs_of_neg neg] at e
      linarith [(hv.2 r hr).2.1]
    rw [abs_of_nonneg pos] at e
    obtain ⟨b,hb',bx,by'⟩ := corner hb hv hp hr px (by linarith [(hv.2 p hp).2.1])
    exact hx.not_ge (diagonal_barrier line e (mem_image_of_mem _ hb') ⟨bx,by'⟩
      (hv.2 p hp).2.1 (hv.2 r hr).1)
  · obtain ⟨a,ha',ea⟩ := high_point hc hb.nonempty v
    obtain ⟨b,hb',bx,by'⟩ := corner hb hv hp ha' px (by linarith)
    have ax := (hv.2 a ha').2.2.2.2.1.resolve_right (by linarith)
    have h := line_barrier line hy (mem_image_of_mem _ ha') (mem_image_of_mem _ hb')
      ⟨ax,(hv.2 a ha').1⟩ ⟨bx,(hv.2 b hb').1⟩
    linarith

theorem continuum_box (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M)
    (hm : continuum M B) : recenter B (supportMin B) ⊆ box ∧ diameterSqLE B 35 := by
  obtain ⟨p,hp,r,hr,hw⟩ := supports hc hb.nonempty
  have d := continuum_chord hc hb hM hm hp hr hw
  obtain ⟨_,_,ha,_,ht⟩ := hm
  have hn := entry_narrow ht.left ha
  have hw' : r 0 - p 0 < 6 := horizontal_bound (d.trans (by norm_num))
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    apply (in_box _).mpr
    intro k
    obtain ⟨a,ea⟩ := attained_min hc hb.nonempty north k
    rw [north_rot] at ea
    change 0 ≤ x k - minimum B north k ∧ x k - minimum B north k ≤ _
    have low := (Remote.bounds hc hx north k).1
    rw [north_rot] at low
    refine ⟨sub_nonneg.mpr low,?_⟩
    rw [← ea]
    obtain ⟨hy,hz⟩ := hn x hx a a.property
    fin_cases k <;> norm_num [side]
    · linarith [(hw x hx).2,(hw a a.property).1]
    · exact sub_le_iff_le_add.mp (abs_le.mp hy).2
    · exact sub_le_iff_le_add.mp (abs_le.mp hz).2
  intro x hx y hy
  have h : |y 0-x 0| ≤ r 0-p 0 := by
    obtain ⟨_,_⟩ := hw x hx
    obtain ⟨_,_⟩ := hw y hy
    rw [abs_le]
    constructor <;> linarith
  unfold sqDist at d
  linarith [span_dist hn hx hy,sq_coord h,sq_nonneg (r 1-p 1),sq_nonneg (r 2-p 2)]

/-- Coordinate differences remove both the pose translation and
the change of material origin. -/
lemma coord_pair {d : P} (hg : g.1 ∈ face) (x y : P) (i : Fin 3) :
    rot g.1 (x-d) i - rot g.1 (y-d) i = world g x i - world g y i := by
  simp only [← rot_diff hg,Pi.sub_apply,sub_sub_sub_cancel_right,world,Pi.add_apply,
    add_sub_add_right_eq_sub]

lemma raw_pair {d : P} (hg : g.1 ∈ face) :
    ∃ f : recenter B d → B, ∀ i j : recenter B d, ∀ k : Fin 3,
      rot g.1 i k - rot g.1 j k = world g (f i) k - world g (f j) k := by
  have pick (i : recenter B d) : ∃ x : B, (i : P) = (x : P)-d := by
    obtain ⟨p,hp,e⟩ := i.property
    exact ⟨⟨p,hp⟩,e.symm⟩
  choose f hf using pick
  refine ⟨f,fun i j k => ?_⟩
  rw [hf i,hf j]
  exact coord_pair hg _ _ _

lemma lower_test (d : P) (hg : g ∈ settings M B) (hz : ∀ p ∈ B, world g p 2 ≤ 1) :
    accepts false 1 g.1 (pts (recenter B d)) := by
  obtain ⟨f,hf⟩ := raw_pair (B:=B) (d:=d) hg.1
  change Lower 1 _ _ _
  constructor
  · intro i j
    simp only [pts,hf]
    linarith [hz _ (f i).property,(hg.2 _ (f j).property).2.2.2.1]
  intro i j k
  simp only [pts,hf]
  rcases (hg.2 _ (f i).property).2.2.2.2.1 with h|h
  · left; linarith [(hg.2 _ (f j).property).1]
  · right; linarith [(hg.2 _ (f k).property).2.1]

lemma upper_test (d : P) (hg : g ∈ settings M B) (hx : ∀ p ∈ B, 0 ≤ world g p 0) :
    accepts true 1 g.1 (pts (recenter B d)) := by
  obtain ⟨f,hf⟩ := raw_pair (B:=B) (d:=d) hg.1
  change Upper 1 _ _ _
  constructor
  · intro i j
    simp only [pts,hf]
    linarith [hx _ (f j).property,(hg.2 _ (f i).property).1]
  intro i j k
  simp only [pts,hf]
  rcases (hg.2 _ (f i).property).2.2.2.2.2 with h|h
  · right; linarith [(hg.2 _ (f k).property).2.2.1]
  · left; linarith [(hg.2 _ (f j).property).2.2.2.1]

lemma span35 (hc : IsCompact B) (he : B.Nonempty) (hd : diameterSqLE B 35)
    (hg : g.1 ∈ face) : high B g - low B g ≤ Real.sqrt 35 := by
  obtain ⟨a,ha,h₁⟩ := low_point hc he g
  obtain ⟨b,hb,h₂⟩ := high_point hc he g
  rw [← h₁,← h₂]
  have h := hd a ha b hb
  rw [← rigid hg a b,sqDist] at h
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 35)]
  linarith [sq_nonneg (world g b 0-world g a 0),sq_nonneg (world g b 2-world g a 2)]

theorem continuum_trace (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M)
    (hm : continuum M B) (d : P) : hasTrace (recenter B d) := by
  have hd := (continuum_box hc hb hM hm).2
  have gap : Real.sqrt 35 < M := lt_of_lt_of_le (by norm_num [Real.sqrt_lt]) hM
  let f : Pose → Frame := fun v => (v.1,phase M (Real.sqrt 35) (low B v))
  have cp : Continuous (fun v => phase M (Real.sqrt 35) (low B v)) :=
    continuous_const.max (continuous_const.min (((low_cont hc).sub continuous_const).div_const _))
  have cf : Continuous f := continuous_fst.prodMk cp
  obtain ⟨p,hp⟩ := hb.nonempty
  obtain ⟨a,b,ha,he,h⟩ := hm
  have en : f a = startFrame := Prod.ext ha.1
    (phase_entry gap ((height_bounds hc hp a).1.trans (ha.2 p hp).2.1))
  have ex : f b ∈ finish (recenter B d) 1 := by
    refine ⟨phase_exit gap (span35 hc hb.nonempty hd h.right.1)
      ((he p hp).2.trans (height_bounds hc hp b).2),?_⟩
    obtain ⟨j,hj⟩ := raw_pair (B:=B) (g:=b) (d:=d) h.right.1
    intro x y
    change rot b.1 x 1 - rot b.1 y 1 ≤ 1
    rw [hj x y 1]
    linarith [(he _ (j y).property).2,(h.right.2 _ (j x).property).2.2.1]
  obtain ⟨T,ct,kt,sub,ea,eb⟩ := h
  refine ⟨f '' T,ct.image cf,kt.image f cf.continuousOn,?_,⟨a,ea,en⟩,f b,mem_image_of_mem _ eb,ex⟩
  rintro _ ⟨v,hv,rfl⟩
  have hg := sub hv
  refine ⟨⟨hg.1,phase_bounds _ _ _⟩,?_,?_⟩
  · by_cases z : ∀ p ∈ B, world v p 2 ≤ 1
    · exact Or.inr (lower_test d hg z)
    push Not at z
    obtain ⟨q,hq,hz⟩ := z
    have hy := (hg.2 q hq).2.2.2.2.2.resolve_right (not_le.mpr hz)
    exact Or.inl (phase_exit gap (span35 hc hb.nonempty hd hg.1)
      (hy.trans (height_bounds hc hq v).2))
  · by_cases x : ∀ p ∈ B, 0 ≤ world v p 0
    · exact Or.inr (upper_test d hg x)
    push Not at x
    obtain ⟨q,hq,hx⟩ := x
    have hy := (hg.2 q hq).2.2.2.2.1.resolve_left (not_le.mpr hx)
    exact Or.inl (phase_entry gap ((height_bounds hc hq v).1.trans hy))

def relaxedVolumes (M : ℝ) : Set ℝ :=
  {v | ∃ B, IsCompact B ∧ IsConnected B ∧ physicalContinuum M B ∧ vol B = v}

theorem normalize_continuum (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hm : physicalContinuum M B) :
    ∃ R ∈ SO, let C := recenter (rotated R B) (supportMin (rotated R B))
             C ⊆ box ∧ IsCompact C ∧ IsConnected C ∧ hasTrace C ∧ vol C = vol B := by
  obtain ⟨g,t,ha,he,hw⟩ := hm
  have h := align_continuum hM ha he hw
  have c := hc.image (rot_continuous g.1)
  have k := hb.image _ (rot_continuous g.1).continuousOn
  exact ⟨g.1,hw.left.1,(continuum_box c k hM h).1,recenter_compact c _,recenter_connected k _,
    continuum_trace c k hM h _,(recenter_vol _ _).trans (rotated_volume hw.left.1 hc)⟩

theorem relaxed_eq (hM : 6 ≤ M) : relaxedVolumes M = traceVolumes := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,hm,rfl⟩
    obtain ⟨R,_,hi,c,k,t,e⟩ := normalize_continuum hM hc hb hm
    exact ⟨_,hi,c,k,t,e⟩
  · rintro ⟨B,hi,hc,hb,ht,rfl⟩
    exact ⟨B,hc,hb,trace_physical hi hc hb ht hM,rfl⟩

theorem relaxed_maximum (hM : 6 ≤ M) :
    IsGreatest (relaxedVolumes M) (6 - ∑' k, Discrete.summand k) := by
  rw [relaxed_eq hM]
  exact trace_maximum

theorem relaxed_interval (hM : 6 ≤ M) :
    relaxedVolumes M = Icc 0 (6 - ∑' k, Discrete.summand k) := by
  ext v
  constructor
  · intro h
    have up := (relaxed_maximum hM).2 h
    obtain ⟨B,_,_,_,rfl⟩ := h
    exact ⟨ENNReal.toReal_nonneg,up⟩
  · rintro ⟨lo,up⟩
    rcases up.eq_or_lt with e|lt
    · rw [e]
      exact (relaxed_maximum hM).1
    obtain ⟨B,c,k,⟨g,t,a,b,w⟩,e⟩ := (volume_interval hM).1 ⟨lo,lt⟩
    exact ⟨B,c,k,⟨g,t,a,b,Spans.of_path w⟩,e⟩

end
end OrourkeSofa.Remote.Limit
