module

public import ConjectureLab.Orourke.RemoteHomothety

/-!
# Passage with independent coordinate errors throughout the motion

A point has margin r if its entire closed, world-axis-aligned cube
of radius r fits. The two reentrant disjunctions admit simultaneous
worst-case coordinate errors. Thus the eroded corridor is again a
corridor, up to a similarity. Both end cuts are protected as well.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Clearance

open Set Matrix Limit Discrete

noncomputable section

def safe (r : ℝ) (F : P → Prop) (p : P) : Prop :=
  ∀ x y z : ℝ, p 0 - r ≤ x → x ≤ p 0 + r → p 1 - r ≤ y → y ≤ p 1 + r →
    p 2 - r ≤ z → z ≤ p 2 + r → F ![x,y,z]

def guard (M r : ℝ) (B : Set P) : Set MatrixPose :=
  {g | g.1 ∈ SO ∧ ∀ p ∈ B, safe r (corridor M) (applyPose g p)}

def passes (M r : ℝ) (B : Set P) : Prop :=
  ∃ g t, (∀ p ∈ B, safe r inlet (applyPose g p)) ∧
    (∀ p ∈ B, safe r (fun q => outlet M q ∧ 1 ≤ q 2) (applyPose t p)) ∧
    JoinedIn (guard M r B) g t

def volumesAt (M r : ℝ) : Set ℝ :=
  {v | ∃ B, IsCompact B ∧ IsConnected B ∧ passes M r B ∧ vol B = v}

def shift (r w : ℝ) (p : P) : P := fun i => w * p i + r

def extend (r w : ℝ) (g : MatrixPose) : MatrixPose := (g.1,shift r w g.2)

def inversePose (r w : ℝ) (g : MatrixPose) : MatrixPose :=
  (g.1,fun i => (g.2 i - r) / w)

def back (g : MatrixPose) (s : ℝ) : MatrixPose := (g.1,![g.2 0-s,g.2 1,g.2 2])

variable {M r w L : ℝ} {B : Set P}

lemma extend_cont (r w : ℝ) : Continuous (extend r w) := by
  unfold extend shift
  fun_prop

lemma inverse_cont (r w : ℝ) : Continuous (inversePose r w) := by
  unfold inversePose
  fun_prop

lemma back_cont (g : MatrixPose) : Continuous (back g) := by
  refine continuous_const.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const.sub continuous_id
  · exact continuous_const
  · exact continuous_const

lemma back_zero (g : MatrixPose) : back g 0 = g := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [back]

lemma back_x (g : MatrixPose) (s : ℝ) (p : P) :
    applyPose (back g s) p 0 = applyPose g p 0 - s := by
  change (g.1 *ᵥ p) 0 + (g.2 0 - s) = ((g.1 *ᵥ p) 0 + g.2 0) - s
  ring

lemma extend_at (r w : ℝ) (g : MatrixPose) (p : P) :
    applyPose (extend r w g) (w • p) = shift r w (applyPose g p) := by
  funext i
  simp only [applyPose,extend,shift,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma inverse_at (r : ℝ) (hw : 0 < w) (g : MatrixPose) (p : P) :
    applyPose g (w • p) = shift r w (applyPose (inversePose r w g) p) := by
  funext i
  simp only [applyPose,inversePose,shift,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma long_enough (hM : 6 ≤ M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) : 6 ≤ L := by
  exact le_of_mul_le_mul_left (by linarith : w*6 ≤ w*L) hw

theorem eroded_corridor_pos (hM : 0 < M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (p : P) :
    safe r (corridor M) (shift r w p) ↔ corridor L p := by
  have hL : 0 < L := pos_of_mul_pos_right (by linarith : 0 < w*L) hw.le
  rw [corridor_iff_pos hL]
  constructor
  · intro h
    have test (a b c : ℝ) (ha : 0 ≤ a ∧ a ≤ 2*r) (hb : 0 ≤ b ∧ b ≤ 2*r)
        (hc : 0 ≤ c ∧ c ≤ 2*r) :
        Translation.Fits M (w*p 0+a) (w*p 1+b) (w*p 2+c) :=
      (corridor_iff_pos hM _).mp (h (w*p 0+a) (w*p 1+b) (w*p 2+c)
        (by unfold shift; linarith) (by unfold shift; linarith)
        (by unfold shift; linarith) (by unfold shift; linarith)
        (by unfold shift; linarith) (by unfold shift; linarith))
    have a : 0 ≤ (0:ℝ) ∧ 0 ≤ 2*r := ⟨le_rfl,by linarith⟩
    have b : 0 ≤ 2*r ∧ 2*r ≤ 2*r := ⟨a.2,le_rfl⟩
    obtain ⟨x,y,_,z,_,_⟩ := test _ _ _ b a a
    obtain ⟨_,_,y',_,l,_⟩ := test _ _ _ a b b
    have u := (test _ _ _ b a b).2.2.2.2.2
    have cancel (s t : ℝ) (v : w*s ≤ w*t) := le_of_mul_le_mul_left v hw
    refine ⟨cancel _ _ (by linarith),cancel _ _ (by linarith),cancel _ _ (by linarith),
      cancel _ _ (by linarith),?_,?_⟩
    · exact l.imp (fun v => cancel _ _ (by linarith)) (fun v => cancel _ _ (by linarith))
    · exact u.imp (fun v => cancel _ _ (by linarith)) (fun v => cancel _ _ (by linarith))
  · rintro ⟨hx,hy,hy',hz,l,u⟩ x y z x₀ x₁ y₀ y₁ z₀ z₁
    unfold shift at *
    apply (corridor_iff_pos hM _).mpr
    change Translation.Fits M x y z
    have mul {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left h hw.le
    refine ⟨by linarith [mul hx],by linarith [mul hy],by linarith [mul hy'],
      by linarith [mul hz],?_,?_⟩
    · exact l.imp (fun v => by linarith [mul v]) (fun v => by linarith [mul v])
    · exact u.imp (fun v => by linarith [mul v]) (fun v => by linarith [mul v])

lemma safe_mono {F G : P → Prop} {p : P} (h : safe r F p) (sub : ∀ q, F q → G q) :
    safe r G p := fun x y z a b c d e f => sub _ (h x y z a b c d e f)

lemma entry_room (hw : 0 < w) (hs : w = 1-2*r)
    {g : MatrixPose} (ha : enters B g) (s : ℝ) :
    ∀ p ∈ copyAt w B, safe r
      (fun q => q 0 ≤ 2*r-s ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1)
      (applyPose (back (extend r w g) s) p) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hy,hy',hz,hz'⟩ := ha p hp
  let t := extend r w g
  have ey : applyPose (back t s) (w • p) 1 = applyPose t (w • p) 1 := rfl
  have ez : applyPose (back t s) (w • p) 2 = applyPose t (w • p) 2 := rfl
  unfold safe
  rw [back_x,ey,ez]
  unfold t
  rw [extend_at]
  intro x y z _ x₁ y₀ y₁ z₀ z₁
  change x ≤ 2*r-s ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1
  unfold shift at *
  have mul {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left h hw.le
  exact ⟨by linarith [mul hx],by linarith [mul hy],by linarith [mul hy'],
    by linarith [mul hz],by linarith [mul hz']⟩

lemma exit_room (hw : 0 < w) (hs : w = 1-2*r) (he : w*L = M+2*r)
    {g : MatrixPose} (hz : exits L B g) (s : ℝ) (hs₀ : 0 ≤ s) :
    ∀ p ∈ copyAt w B, safe r (fun q => outlet M q ∧ s ≤ q 2)
      (applyPose (slide (extend r w g) s) p) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hx',hy,hy',hz'⟩ := hz p hp
  let t := extend r w g
  have ex : applyPose (slide t s) (w • p) 0 = applyPose t (w • p) 0 := rfl
  have ey : applyPose (slide t s) (w • p) 1 = applyPose t (w • p) 1 := rfl
  unfold safe
  rw [slide_z,ex,ey]
  unfold t
  rw [extend_at]
  intro x y z x₀ x₁ y₀ y₁ z₀ _
  change (0 ≤ x ∧ x ≤ 1 ∧ M+1 ≤ y ∧ y ≤ M+2 ∧ 0 ≤ z) ∧ s ≤ z
  unfold shift at *
  have mul {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left h hw.le
  have hy₀ := mul hy
  have hy₁ := mul hy'
  have l : s ≤ z := by linarith [mul hz']
  exact ⟨⟨by linarith [mul hx],by linarith [mul hx'],by linarith,by linarith,hs₀.trans l⟩,l⟩

theorem insert_margin_pos (hM : 0 < M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (h : travels L B) : passes M r (copyAt w B) := by
  obtain ⟨g,t,ha,hz,hwk⟩ := h
  have ht : t ∈ legal L B := by simpa using hwk.somePath_mem 1
  have first : JoinedIn (guard M r (copyAt w B)) (extend r w g) (back (extend r w g) 1) := by
    refine JoinedIn.ofLine (back_cont _).continuousOn (back_zero _) rfl ?_
    rintro _ ⟨s,hs',rfl⟩
    refine ⟨initial_matrix (g:=g) hwk,?_⟩
    intro p hp
    refine safe_mono (entry_room hw hs ha s p hp) ?_
    rintro q ⟨x,y,y',z,z'⟩
    rcases le_total (q 0) 0 with a|a
    · exact Or.inl ⟨a,y,y',z,z'⟩
    · exact Or.inr (Or.inl ⟨a,by linarith [hs'.1],y,by linarith,z,z'⟩)
  have last : JoinedIn (guard M r (copyAt w B)) (extend r w t) (slide (extend r w t) 1) := by
    refine JoinedIn.ofLine (slide_cont _).continuousOn (slide_zero _) rfl ?_
    rintro _ ⟨s,hs',rfl⟩
    exact ⟨ht.1,fun p hp => safe_mono (exit_room hw hs he hz s hs'.1 p hp)
      (fun _ h => Or.inr (Or.inr h.1))⟩
  have mid : JoinedIn (guard M r (copyAt w B)) (extend r w g) (extend r w t) := by
    refine (hwk.map (extend_cont r w).continuousOn).mono ?_
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨hq.1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [extend_at,eroded_corridor_pos hM hr hw hs he]
    exact hq.2 p hp
  refine ⟨_,_,?_,exit_room hw hs he hz 1 zero_le_one,first.symm.trans (mid.trans last)⟩
  intro p hp
  exact safe_mono (entry_room hw hs ha 1 p hp)
    (fun _ h => ⟨h.1.trans (by linarith),h.2⟩)

lemma extreme_corners (hr : 0 ≤ r) {F : P → Prop} {p : P} (h : safe r F (shift r w p)) :
    F ![w*p 0,w*p 1,w*p 2] ∧ F ![w*p 0+2*r,w*p 1+2*r,w*p 2+2*r] := by
  constructor <;> apply h <;> unfold shift <;> linarith

lemma unscale_entry (hr : 0 ≤ r) (hw : 0 < w) (hs : w = 1-2*r)
    {p : P} (h : safe r inlet (shift r w p)) : inlet p := by
  obtain ⟨_,y,_,z,_⟩ := (extreme_corners hr h).1
  obtain ⟨x,_,y',_,z'⟩ := (extreme_corners hr h).2
  change 0 ≤ w*p 2 at z
  change w*p 2+2*r ≤ 1 at z'
  simp only [cons_val_zero,cons_val_one] at *
  have cancel (s t : ℝ) (v : w*s ≤ w*t) := le_of_mul_le_mul_left v hw
  exact ⟨cancel _ _ (by linarith),cancel _ _ (by linarith),cancel _ _ (by linarith),
    cancel _ _ (by linarith),cancel _ _ (by linarith)⟩

lemma unscale_exit (hr : 0 ≤ r) (hw : 0 < w) (hs : w = 1-2*r)
    (he : w*L = M+2*r) {p : P} (h : safe r (outlet M) (shift r w p)) : outlet L p := by
  obtain ⟨x,_,y,_,z⟩ := (extreme_corners hr h).1
  obtain ⟨_,x',_,y',_⟩ := (extreme_corners hr h).2
  change 0 ≤ w*p 2 at z
  simp only [cons_val_zero,cons_val_one] at *
  have cancel (s t : ℝ) (v : w*s ≤ w*t) := le_of_mul_le_mul_left v hw
  exact ⟨cancel _ _ (by linarith),cancel _ _ (by linarith),cancel _ _ (by linarith),
    cancel _ _ (by linarith),cancel _ _ (by linarith)⟩

theorem passage_iff_pos (hM : 0 < M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) :
    passes M r (copyAt w B) ↔ travels L B := by
  refine ⟨?_,insert_margin_pos hM hr hw hs he⟩
  rintro ⟨g,t,ha,hz,path⟩
  refine ⟨inversePose r w g,inversePose r w t,?_,?_,
    (path.map (inverse_cont r w).continuousOn).mono ?_⟩
  · intro p hp
    have h := ha _ (mem_image_of_mem _ hp)
    rw [inverse_at r hw] at h
    exact unscale_entry hr hw hs h
  · intro p hp
    have h := hz _ (mem_image_of_mem _ hp)
    rw [inverse_at r hw] at h
    exact unscale_exit hr hw hs he (safe_mono h (fun _ h' => h'.1))
  · rintro _ ⟨q,hq,rfl⟩
    refine ⟨hq.1,?_⟩
    intro p hp
    have h := hq.2 _ (mem_image_of_mem _ hp)
    rw [inverse_at r hw,eroded_corridor_pos hM hr hw hs he] at h
    exact h

lemma uncopy (hw : 0 < w) (B : Set P) : copyAt w (copyAt w⁻¹ B) = B := by
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    change w • w⁻¹ • q ∈ B
    rwa [smul_inv_smul₀ hw.ne']
  · intro hp
    exact ⟨_,⟨p,hp,rfl⟩,smul_inv_smul₀ hw.ne' p⟩

theorem volume_image_pos (hM : 0 < M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) :
    volumesAt M r = (fun v => w^3*v) '' physicalVolumes L := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,hp,rfl⟩
    have h : Continuous (fun p : P => w⁻¹ • p) := by fun_prop
    have c : IsCompact (copyAt w⁻¹ B) := hc.image h
    have p : travels L (copyAt w⁻¹ B) := (passage_iff_pos hM hr hw hs he).mp
      (by rwa [uncopy hw])
    refine ⟨_,⟨_,c,hb.image _ h.continuousOn,p,rfl⟩,?_⟩
    change w^3 * vol (copyAt w⁻¹ B) = vol B
    rw [← copy_volume c hw,uncopy hw]
  · rintro ⟨_,⟨B,hc,hb,hp,rfl⟩,rfl⟩
    have h : Continuous (fun p : P => w • p) := by fun_prop
    exact ⟨_,hc.image h,hb.image _ h.continuousOn,insert_margin_pos hM hr hw hs he hp,
      copy_volume hc hw⟩

theorem eroded_corridor (hM : 6 ≤ M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (p : P) :
    safe r (corridor M) (shift r w p) ↔ corridor L p :=
  eroded_corridor_pos (by linarith) hr hw hs he p

theorem insert_margin (hM : 6 ≤ M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (h : travels L B) : passes M r (copyAt w B) :=
  insert_margin_pos (by linarith) hr hw hs he h

theorem passage_iff (hM : 6 ≤ M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) :
    passes M r (copyAt w B) ↔ travels L B :=
  passage_iff_pos (by linarith) hr hw hs he

theorem volume_image (hM : 6 ≤ M) (hr : 0 ≤ r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) :
    volumesAt M r = (fun v => w^3*v) '' physicalVolumes L :=
  volume_image_pos (by linarith) hr hw hs he

/-- The protected volumes at any distant length form the scaled image of
the ordinary volume set at the very same length. -/
theorem protected_volumes (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r < 1/2) :
    volumesAt M r = (fun v => (1-2*r)^3*v) '' physicalVolumes M := by
  have hw : 0 < 1-2*r := by linarith
  have he := mul_div_cancel₀ (M+2*r) hw.ne'
  have hL := long_enough hM hr hw rfl he
  rw [volume_image hM hr hw rfl he,physical_eq hL,volumes_eq hL,physical_eq hM,volumes_eq hM]

theorem protected_lub (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r < 1/2) :
    IsLUB (volumesAt M r) ((1-2*r)^3 * (6 - ∑' k, summand k)) := by
  have hw : 0 < 1-2*r := by linarith
  have hp := pow_pos hw 3
  have h := integer_lub hM
  rw [protected_volumes hM hr hr']
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact mul_le_mul_of_nonneg_left (h.1 hv) hp.le
  · intro v hv
    rw [mul_comm]
    apply (le_div_iff₀ hp).mp
    apply h.2
    intro x hx
    rw [le_div_iff₀ hp,mul_comm]
    exact hv (mem_image_of_mem _ hx)

theorem protected_attainment (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r < 1/2) :
    (1-2*r)^3 * (6 - ∑' k, summand k) ∈ volumesAt M r ↔
      6 - ∑' k, summand k ∈ physicalVolumes M := by
  have hw : 0 < 1-2*r := by linarith
  rw [protected_volumes hM hr hr']
  constructor
  · rintro ⟨v,hv,he⟩
    rwa [← mul_left_cancel₀ (pow_pos hw 3).ne' he]
  · exact mem_image_of_mem _

def robustVolumes (M : ℝ) : Set ℝ :=
  {v | ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ v ∈ volumesAt M r}

lemma positive_value (hM : 6 ≤ M) : 0 < 6 - ∑' k, summand k := by
  have h := (integer_enclosure hM (by decide : 0 < (1:ℕ))).1
  rw [base_count,(integer_series hM).2.1] at h
  exact lt_of_lt_of_le (by norm_num) h

lemma choose_margin {v V : ℝ} (hv : 0 ≤ v) (hlt : v < V) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ v < (1-2*r)^3*V := by
  have hp := hv.trans_lt hlt
  let r := (V-v)/(12*V)
  have hr : 0 < r := div_pos (sub_pos.mpr hlt) (by positivity)
  have h : r < 1/2 := (div_lt_iff₀ (by positivity : 0 < 12*V)).mpr (by linarith)
  have he : r * (12*V) = V-v := div_mul_cancel₀ _ (by positivity)
  have ha : 1-6*r ≤ (1-2*r)^3 := by
    linarith only [mul_nonneg (sq_nonneg r) (show 0 ≤ 12-8*r by linarith)]
  exact ⟨r,hr,h,lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_right ha hp.le)⟩

theorem robust_interval (hM : 6 ≤ M) :
    robustVolumes M = Ico 0 (6 - ∑' k, summand k) := by
  ext v
  constructor
  · rintro ⟨r,hr,hr',h⟩
    have hi := (protected_lub hM hr.le hr').1 h
    have hw : 0 < 1-2*r := by linarith
    have hw' : 1-2*r < 1 := by linarith
    have hp : (1-2*r)^3 < 1 := pow_lt_one₀ hw.le hw' (by decide)
    obtain ⟨B,_,_,_,rfl⟩ := h
    exact ⟨ENNReal.toReal_nonneg,hi.trans_lt (mul_lt_of_lt_one_left (positive_value hM) hp)⟩
  · rintro ⟨hz,hv⟩
    obtain ⟨r,hr,hr',h⟩ := choose_margin hz hv
    refine ⟨r,hr,hr',?_⟩
    rw [protected_volumes hM hr.le hr']
    have hw : 0 < 1-2*r := by linarith
    have hp := pow_pos hw 3
    refine ⟨v/(1-2*r)^3,(volume_interval hM).1 ⟨div_nonneg hz hp.le,?_⟩,mul_div_cancel₀ v hp.ne'⟩
    rw [div_lt_iff₀ hp,mul_comm]
    exact h

end
end OrourkeSofa.Remote.Clearance
