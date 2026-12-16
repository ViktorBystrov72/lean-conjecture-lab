import RemoteFaceTransfer
import RemoteRightLimit

/-!
# Two tests for volumes above the open-corridor value

Stretching across the width and lengthening the corridor use different
pairs of faces. A body beating the right limit must fail both tests.
-/

namespace OrourkeSofa.Remote.UnitContacts

open Set Topology Filter Limit Clearance Distant Opposition Transfer Margins RightLimit FaceTransfer
noncomputable section

variable {B : Set P} {p q : P} {g t : MatrixPose} {M L d v : ℝ}

theorem open_ceiling (hm : 0 < M)
    (ev : ∀ᶠ L in 𝓝[>] M, v ∈ physicalVolumes L) : v ≤ sSup (openVolumes M) := by
  apply ge_of_tendsto (right_limit hm)
  filter_upwards [ev,self_mem_nhdsWithin] with L h hL
  exact le_csSup (bounded (hm.trans hL)) h

theorem open_positive (hm : 0 < M) : 0 < sSup (openVolumes M) := by
  obtain ⟨x,hx,h⟩ := positive_witness (by linarith : 0 < M+1)
  have h' : ((M+1)/(M+1+1))^3*x ∈ openVolumes M :=
    (open_image hm).mpr ⟨M+1,by linarith,x,hx,rfl⟩
  rw [open_sup hm]
  exact lt_trans (by positivity) (strict_open hm h')

theorem open_le (hm : 0 < M) : sSup (openVolumes M) ≤ valueAt M := by
  rw [open_sup hm,← value_rate hm]
  exact mul_le_mul_of_nonneg_left (rate_above hm) (by positivity)

theorem contact (hm : 0 < M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : sSup (openVolumes M) ≤ vol B) (ha : enters B g) (hz : exits M B t)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s p, p ∈ B ∧ applyPose (γ s) p ∈ frontier {q | corridor M q} := by
  by_contra! no
  have hi (s) (p : P) (hp : p ∈ B) : applyPose (γ s) p ∈ interior {q | corridor M q} := by
    by_contra hn
    exact no s p hp ⟨subset_closure ((hγ s).2 p hp),hn⟩
  have h : vol B ∈ openVolumes M := ⟨B,hc,hb,rfl,g,t,ha,hz,γ,hγ,hi⟩
  rw [open_sup hm] at hv
  exact (strict_open hm h).not_ge hv

theorem unit_nonneg (hm : 0 < M) (hp : corridor M p) (hq : corridor M q) :
    0 ≤ unitScore M p q := by
  have y := ((corridor_iff_pos hm _).mp hp).2.1
  have z := ((corridor_iff_pos hm _).mp hq).2.2.1
  have pair (i) := add_nonneg (nonnegative_pos hm hp i).1 (nonnegative_pos hm hq i).2
  exact le_min (pair 0) (le_min (add_nonneg y (le_max_of_le_left (abs_nonneg _)))
    (le_min (add_nonneg (le_max_of_le_left (abs_nonneg _)) (sub_nonneg.mpr z)) (pair 2)))

theorem outer_nonneg (hm : 0 < M) (hp : corridor M p) (hq : corridor M q) :
    0 ≤ outerScore M p q :=
  add_nonneg ((corridor_iff_pos hm _).mp hp).2.1
    (sub_nonneg.mpr ((corridor_iff_pos hm _).mp hq).2.2.1)

theorem cross_nonneg (M : ℝ) (p q : P) : 0 ≤ crossScore M p q :=
  add_nonneg (le_max_of_le_left (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _))

theorem faces_of_unit (hm : 0 < M) (hp : corridor M p) (hq : corridor M q)
    (h : unitScore M p q ≤ 0) : faces M p q := by
  obtain ⟨_,py,_,pz,_⟩ := (corridor_iff_pos hm _).mp hp
  obtain ⟨qx,_,qy,_,_⟩ := (corridor_iff_pos hm _).mp hq
  rcases min_le_iff.mp h with a|a
  · change max |p 0| (1-p 1) + (1-q 0) ≤ 0 at a
    obtain ⟨u,v⟩ := zero_face (show max |p 0| (1-p 1) ≤ 0 by linarith)
    exact Or.inl ⟨u,by linarith,by linarith [le_max_left |p 0| (1-p 1),abs_nonneg (p 0)]⟩
  rcases min_le_iff.mp a with a|a
  · change p 1 + max |1-q 1| (q 0) ≤ 0 at a
    obtain ⟨u,v⟩ := zero_face (show max |1-q 1| (q 0) ≤ 0 by linarith)
    exact Or.inr (Or.inl ⟨by linarith [show 0 ≤ max |1-q 1| (q 0) from le_max_of_le_left (abs_nonneg _)],by linarith,v⟩)
  rcases min_le_iff.mp a with a|a
  · change max |p 1-(M+1)| (1-p 2) + (M+2-q 1) ≤ 0 at a
    obtain ⟨u,v⟩ := zero_face (show max |p 1-(M+1)| (1-p 2) ≤ 0 by linarith)
    exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,
      by linarith [le_max_left |p 1-(M+1)| (1-p 2),abs_nonneg (p 1-(M+1))]⟩))
  · change p 2 + max |1-q 2| (q 1-(M+1)) ≤ 0 at a
    obtain ⟨u,v⟩ := zero_face (show max |1-q 2| (q 1-(M+1)) ≤ 0 by linarith)
    exact Or.inr (Or.inr (Or.inr ⟨by linarith [show 0 ≤ max |1-q 2| (q 1-(M+1)) from le_max_of_le_left (abs_nonneg _)],by linarith,by linarith⟩))

def allowance (M : ℝ) (p q : P) := min (unitScore M p q) (outerScore M p q / (M+2))

theorem allowance_cont (M : ℝ) :
    Continuous (fun z : P × P => allowance M z.1 z.2) := by
  change Continuous (fun z : P × P =>
    min (min (max |z.1 0| (1-z.1 1) + (1-z.2 0)) (min (z.1 1 + highInner z.2)
      (min (lowInner M z.1 + (M+2-z.2 1)) (z.1 2 + max |1-z.2 2| (z.2 1-(M+1))))))
        ((z.1 1+(M+2-z.2 1))/(M+2)))
  unfold lowInner highInner
  fun_prop

set_option maxHeartbeats 600000 in
theorem min_event (hc : IsCompact B) (hb : B.Nonempty)
    (γ : Path g t) {f : P → P → ℝ} (c : Continuous (fun z : P × P => f z.1 z.2)) :
    ∃ s x y, x ∈ B ∧ y ∈ B ∧
      ∀ u a, a ∈ B → ∀ b ∈ B,
        f (applyPose (γ s) x) (applyPose (γ s) y) ≤ f (applyPose (γ u) a) (applyPose (γ u) b) := by
  let F := fun z : Event => f (applyPose z.1 z.2.1) (applyPose z.1 z.2.2)
  have c₁ : Continuous (fun z : Event => applyPose z.1 z.2.1) :=
    action_cont.comp (continuous_fst.prodMk continuous_snd.fst)
  have c₂ : Continuous (fun z : Event => applyPose z.1 z.2.2) :=
    action_cont.comp (continuous_fst.prodMk continuous_snd.snd)
  have cf := c.comp (c₁.prodMk c₂)
  change Continuous F at cf
  obtain ⟨p,hp⟩ := hb
  obtain ⟨⟨_,x,y⟩,⟨⟨s,rfl⟩,hx,hy⟩,h⟩ := ((isCompact_range γ.continuous).prod (hc.prod hc)).exists_isMinOn
    ⟨(γ 0,p,p),mem_range_self _,hp,hp⟩ cf.continuousOn
  exact ⟨s,x,y,hx,hy,fun u a ha b hb =>
    h (show (γ u,a,b) ∈ range γ ×ˢ B ×ˢ B from ⟨mem_range_self _,ha,hb⟩)⟩

/-- If the four unit pairs and the two outer faces allow a positive
fraction d, the dilated body passes at every sufficiently close
longer gap. The two inner faces impose no condition on d here. -/
theorem stretch_bound (hm : 0 < M) (hc : IsCompact B) (hb : IsConnected B)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) (hd : 0 < d) (hd' : d < 1)
    (gap : ∀ s x, x ∈ B → ∀ y ∈ B, d ≤ allowance M (applyPose (γ s) x) (applyPose (γ s) y)) :
    vol B ≤ (1-d)^3*sSup (openVolumes M) := by
  have hw : 0 < 1-d := by linarith
  have limitGap : M < M/(1-d) := (lt_div_iff₀ hw).mpr (by nlinarith)
  have ev : ∀ᶠ L in 𝓝[>] M, vol (copyAt (1-d)⁻¹ B) ∈ physicalVolumes L := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds limitGap)] with L hL h
    change M < L at hL
    change L < M/(1-d) at h
    have room := (lt_div_iff₀ hw).mp h
    refine ⟨_,copy_compact hc _,copy_connected hb _,
      lift_passage hm (hm.trans hL) hw (d:=d) (by ring) rfl hc ha hz hs γ hγ ?_,rfl⟩
    intro s x hx y hy
    obtain ⟨a,b⟩ := le_min_iff.mp (gap s x hx y hy)
    have c := (le_div_iff₀ (by linarith : 0 < M+2)).mp b
    refine ⟨a,?_,?_⟩
    · linarith only [c,mul_lt_mul_of_pos_left hL hw]
    · exact le_trans (by linarith : d-(M+1-(1-d)*(L+1)) ≤ 0) (cross_nonneg _ _ _)
  have h := open_ceiling hm ev
  rw [copy_volume hc (inv_pos.mpr hw),inv_pow,inv_mul_le_iff₀ (pow_pos hw 3)] at h
  exact h

theorem zero_allowance (hm : 0 < M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : sSup (openVolumes M) ≤ vol B) (ha : enters B g) (hz : exits M B t)
    (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2) (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s x y, x ∈ B ∧ y ∈ B ∧
      (faces M (applyPose (γ s) x) (applyPose (γ s) y) ∨
        (applyPose (γ s) x 1 = 0 ∧ applyPose (γ s) y 1 = M+2)) := by
  obtain ⟨s,x,y,hx,hy,minimal⟩ := min_event hc hb.nonempty γ (f:=allowance M) (allowance_cont M)
  let z := allowance M (applyPose (γ s) x) (applyPose (γ s) y)
  have hz' : z ≤ 0 := by
    by_contra! pos
    let d := min z (1/2)
    have hd : 0 < d := lt_min pos (by norm_num)
    have hd' : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h := stretch_bound hm hc hb ha hz hs γ hγ hd hd'
      (fun u a h₁ b h₂ => (min_le_left _ _).trans (minimal u a h₁ b h₂))
    exact (mul_lt_of_lt_one_left (open_positive hm)
      (pow_lt_one₀ (by linarith : 0 ≤ 1-d) (by linarith) (by decide : 3 ≠ 0))).not_ge (hv.trans h)
  refine ⟨s,x,y,hx,hy,?_⟩
  rcases min_le_iff.mp hz' with h|h
  · exact Or.inl (faces_of_unit hm ((hγ s).2 x hx) ((hγ s).2 y hy) h)
  · have a := ((corridor_iff_pos hm _).mp ((hγ s).2 x hx)).2.1
    have b := ((corridor_iff_pos hm _).mp ((hγ s).2 y hy)).2.2.1
    have e := (div_le_iff₀ (by linarith : 0 < M+2)).mp h
    unfold outerScore at e
    exact Or.inr ⟨by linarith,by linarith⟩

theorem unit_contact (hm : Real.sqrt 33-2 < M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : sSup (openVolumes M) ≤ vol B) (ha : enters B g) (hz : exits M B t)
    (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2) (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s x y, x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ faces M (applyPose (γ s) x) (applyPose (γ s) y) := by
  obtain ⟨pos,room⟩ := Compression.room_of_target hm.le le_rfl
  obtain ⟨s,x,y,hx,hy,h⟩ := zero_allowance pos hc hb hv ha hz hs γ hγ
  rcases h with h|⟨a,b⟩
  · refine ⟨s,x,y,hx,hy,?_,h⟩
    obtain ⟨i,hi⟩ := unit_pair h
    intro e
    rw [e,sub_self] at hi
    exact zero_ne_one hi
  · have d := Compression.diameter hb pos room
      (show travels M B from ⟨g,t,ha,hz,γ,hγ⟩) x hx y hy
    rw [← rigid_pose (hγ s).1,sqDist,a,b,sub_zero] at d
    have big : 33 < (M+2)^2 := by
      exact (Real.sqrt_lt (by norm_num) (by linarith)).mp (by linarith)
    linarith only [d,big,sq_nonneg (applyPose (γ s) y 0-applyPose (γ s) x 0),
      sq_nonneg (applyPose (γ s) y 2-applyPose (γ s) x 2)]

theorem longer (hm : 0 < M) (hc : IsCompact B)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) (hl : M ≤ L)
    (gap : ∀ s x, x ∈ B → ∀ y ∈ B, L-M ≤ crossScore M (applyPose (γ s) x) (applyPose (γ s) y)) :
    travels L B := by
  have h := lift_passage hm (hm.trans_le hl) zero_lt_one (d:=0) (b:=M-L)
    (by ring) (by ring) hc ha hz hs γ hγ
  have pass : travels L (copyAt (1:ℝ)⁻¹ B) := by
    apply h
    intro s x hx y hy
    exact ⟨unit_nonneg hm ((hγ s).2 x hx) ((hγ s).2 y hy),
      le_trans (by linarith : M-L+0 ≤ 0) (outer_nonneg hm ((hγ s).2 x hx) ((hγ s).2 y hy)),
      by linarith [gap s x hx y hy]⟩
  simpa [copyAt] using pass

/-- A strict excess over the right limit forces a second type of
contact, possibly at a different pose than the unit pair. -/
theorem cross_contact (hm : 0 < M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : sSup (openVolumes M) < vol B) (ha : enters B g) (hz : exits M B t)
    (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2) (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s x y, x ∈ B ∧ y ∈ B ∧ applyPose (γ s) x 1 = M+1 ∧ 1 ≤ applyPose (γ s) x 2 ∧
      applyPose (γ s) y 1 = 1 ∧ applyPose (γ s) y 0 ≤ 0 := by
  have c : Continuous (fun z : P × P => crossScore M z.1 z.2) := by
    unfold crossScore lowInner highInner
    fun_prop
  obtain ⟨s,x,y,hx,hy,minimal⟩ := min_event hc hb.nonempty γ (f:=crossScore M) c
  let z := crossScore M (applyPose (γ s) x) (applyPose (γ s) y)
  have h : z ≤ 0 := by
    by_contra! pos
    apply hv.not_ge
    apply open_ceiling hm
    have high : M < M+z := by linarith
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds high)] with L hL h
    change M < L at hL
    change L < M+z at h
    exact ⟨B,hc,hb,longer hm hc ha hz hs γ hγ hL.le
      (fun u a h₁ b h₂ => (show L-M ≤ z by linarith).trans (minimal u a h₁ b h₂)),rfl⟩
  change lowInner M (applyPose (γ s) x) + highInner (applyPose (γ s) y) ≤ 0 at h
  have p : 0 ≤ lowInner M (applyPose (γ s) x) := le_max_of_le_left (abs_nonneg _)
  have q : 0 ≤ highInner (applyPose (γ s) y) := le_max_of_le_left (abs_nonneg _)
  obtain ⟨a,b⟩ := zero_face (show lowInner M (applyPose (γ s) x) ≤ 0 by linarith)
  obtain ⟨c,d⟩ := zero_face (show highInner (applyPose (γ s) y) ≤ 0 by linarith)
  exact ⟨s,x,y,hx,hy,by linarith,by linarith,by linarith,d⟩

#print axioms open_ceiling
#print axioms open_positive
#print axioms open_le
#print axioms contact
#print axioms unit_nonneg
#print axioms outer_nonneg
#print axioms cross_nonneg
#print axioms faces_of_unit
#print axioms allowance_cont
#print axioms min_event
#print axioms stretch_bound
#print axioms zero_allowance
#print axioms unit_contact
#print axioms longer
#print axioms cross_contact

end
end OrourkeSofa.Remote.UnitContacts
