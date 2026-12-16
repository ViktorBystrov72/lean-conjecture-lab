module

public import ConjectureLab.Orourke.RemoteClearance

/-!
# Every ordinary maximizer meets the actual corridor boundary

The entrance and exit cuts are artificial. Starting with positive
clearance from the corridor complement only, move the marked ends
slightly to obtain two protected cuts and then clear the exit.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Clearance

open Set Matrix Limit Discrete Metric

noncomputable section

variable {M r : ℝ} {B : Set P} {g t : MatrixPose}

def nudge (g : MatrixPose) (a b s : ℝ) : MatrixPose :=
  (g.1,![g.2 0+s*a,g.2 1+s*b,g.2 2])

lemma nudge_cont (g : MatrixPose) (a b : ℝ) : Continuous (nudge g a b) := by
  refine continuous_const.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const.add (continuous_id.mul continuous_const)
  · exact continuous_const.add (continuous_id.mul continuous_const)
  · exact continuous_const

lemma nudge_zero (g : MatrixPose) (a b : ℝ) : nudge g a b 0 = g := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [nudge]

lemma nudge_at (g : MatrixPose) (p : P) (a b s : ℝ) :
    applyPose (nudge g a b s) p 0 = applyPose g p 0 + s*a ∧
    applyPose (nudge g a b s) p 1 = applyPose g p 1 + s*b ∧
    applyPose (nudge g a b s) p 2 = applyPose g p 2 := by
  simp [nudge,applyPose,add_assoc]

lemma nudge_valid (hg : g ∈ guard M (3*r) B) (hr : 0 ≤ r)
    {a b : ℝ} (ha : -2*r ≤ a ∧ a ≤ 2*r) (hb : -2*r ≤ b ∧ b ≤ 2*r)
    {s : ℝ} (h : s ∈ unitInterval) :
    nudge g a b s ∈ guard M r B := by
  have mul (x : ℝ) (hx : -2*r ≤ x ∧ x ≤ 2*r) : -2*r ≤ s*x ∧ s*x ≤ 2*r := by
    have hl := mul_le_mul_of_nonneg_left hx.1 h.1
    have hu := mul_le_mul_of_nonneg_left hx.2 h.1
    have hp := mul_le_mul_of_nonneg_right h.2 hr
    constructor <;> linarith
  have ha' := mul a ha
  have hb' := mul b hb
  refine ⟨hg.1,?_⟩
  intro p hp
  obtain ⟨x,y,z⟩ := nudge_at g p a b s
  unfold safe
  rw [x,y,z]
  intro X Y Z x₀ x₁ y₀ y₁ z₀ z₁
  exact hg.2 p hp X Y Z (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

lemma nudge_path (hg : g ∈ guard M (3*r) B) (hr : 0 ≤ r)
    {a b : ℝ} (ha : -2*r ≤ a ∧ a ≤ 2*r) (hb : -2*r ≤ b ∧ b ≤ 2*r) :
    JoinedIn (guard M r B) g (nudge g a b 1) := by
  refine JoinedIn.ofLine (nudge_cont _ _ _).continuousOn (nudge_zero _ _ _) rfl ?_
  rintro _ ⟨s,h,rfl⟩
  exact nudge_valid hg hr ha hb h

lemma entry_arm_pos (hM : 0 < M) {p : P} (hp : corridor M p) (hx : p 0 < 0) : inlet p := by
  obtain ⟨_,y,_,z,l,u⟩ := (corridor_iff_pos hM _).mp hp
  have h := l.resolve_left (not_le.mpr hx)
  exact ⟨hx.le,y,h,z,u.resolve_left (by linarith)⟩

lemma exit_arm_pos (hM : 0 < M) {p : P} (hp : corridor M p) (hy : M+1 ≤ p 1) : outlet M p := by
  obtain ⟨x,_,y,z,l,_⟩ := (corridor_iff_pos hM _).mp hp
  exact ⟨l.resolve_right (by linarith),x,hy,y,z⟩

lemma slide_protected (ht : t.1 ∈ SO) (hz : ∀ p ∈ B, safe r (outlet M) (applyPose t p)) :
    JoinedIn (guard M r B) t (slide t 1) ∧
    ∀ p ∈ B, safe r (fun q => outlet M q ∧ 1 ≤ q 2) (applyPose (slide t 1) p) := by
  have step (s : ℝ) (hs : 0 ≤ s) :
      ∀ p ∈ B, safe r (fun q => outlet M q ∧ s ≤ q 2) (applyPose (slide t s) p) := by
    intro p hp
    have ex : applyPose (slide t s) p 0 = applyPose t p 0 := rfl
    have ey : applyPose (slide t s) p 1 = applyPose t p 1 := rfl
    unfold safe
    rw [ex,ey,slide_z]
    intro x y z x₀ x₁ y₀ y₁ z₀ z₁
    obtain ⟨a,b,c,d,e⟩ := hz p hp x y (z-s) x₀ x₁ y₀ y₁ (by linarith) (by linarith)
    change 0 ≤ z-s at e
    exact ⟨⟨a,b,c,d,show 0 ≤ z by linarith⟩,show s ≤ z by linarith⟩
  refine ⟨JoinedIn.ofLine (slide_cont t).continuousOn (slide_zero _) rfl ?_,step 1 zero_le_one⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨ht,fun p hp => safe_mono (step s hs.1 p hp) (fun _ h => Or.inr (Or.inr h.1))⟩

theorem protect_cuts_pos (hM : 0 < M) (hr : 0 < r)
    (ha : enters B g) (hz : exits M B t) (path : JoinedIn (guard M (3*r) B) g t) :
    passes M r B := by
  have hg : g ∈ guard M (3*r) B := by simpa using path.somePath_mem 0
  have ht : t ∈ guard M (3*r) B := by simpa using path.somePath_mem 1
  have n : -2*r ≤ -2*r ∧ -2*r ≤ 2*r := ⟨le_rfl,by linarith⟩
  have z : -2*r ≤ 0 ∧ 0 ≤ 2*r := ⟨by linarith,by linarith⟩
  have p : -2*r ≤ 2*r ∧ 2*r ≤ 2*r := ⟨by linarith,le_rfl⟩
  have hn := nudge_valid hg hr.le n z (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one,le_rfl⟩)
  have hq := nudge_valid ht hr.le z p (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one,le_rfl⟩)
  have last : ∀ x ∈ B, safe r (outlet M) (applyPose (nudge t 0 (2*r) 1) x) := by
    intro x hx X Y Z a b c d e f
    refine exit_arm_pos hM (hq.2 x hx X Y Z a b c d e f) ?_
    change M+1 ≤ Y
    rw [(nudge_at _ _ _ _ _).2.1] at c
    linarith [(hz x hx).2.2.1]
  obtain ⟨he,hf⟩ := slide_protected hq.1 last
  have mid : JoinedIn (guard M r B) g t := by
    refine path.mono ?_
    intro v hv
    have h := nudge_valid hv hr.le z z (show (0:ℝ) ∈ unitInterval from ⟨le_rfl,zero_le_one⟩)
    rwa [nudge_zero] at h
  refine ⟨_,_,?_,hf,(nudge_path hg hr.le n z).symm.trans
    (mid.trans ((nudge_path ht hr.le z p).trans he))⟩
  intro x hx X Y Z a b c d e f
  refine entry_arm_pos hM (hn.2 x hx X Y Z a b c d e f) ?_
  change X < 0
  rw [(nudge_at _ _ _ _ _).1] at b
  linarith [(ha x hx).1]

lemma cube_dist {p : P} (hr : 0 ≤ r)
    {x y z : ℝ} (a : p 0-r ≤ x) (b : x ≤ p 0+r)
    (c : p 1-r ≤ y) (d : y ≤ p 1+r) (e : p 2-r ≤ z) (f : z ≤ p 2+r) :
    dist (![x,y,z] : P) p ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  rw [Real.dist_eq,abs_le]
  fin_cases i
  · change -r ≤ x-p 0 ∧ x-p 0 ≤ r
    constructor <;> linarith
  · change -r ≤ y-p 1 ∧ y-p 1 ≤ r
    constructor <;> linarith
  · change -r ≤ z-p 2 ∧ z-p 2 ≤ r
    constructor <;> linarith

lemma interior_passes_pos (hM : 0 < M) (hc : IsCompact B)
    (ha : enters B g) (hz : exits M B t)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B)
    (hi : ∀ s p, p ∈ B → applyPose (γ s) p ∈ interior {q | corridor M q}) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ passes M r B := by
  let F := fun v : MatrixPose × P => applyPose v.1 v.2
  have hF : Continuous F :=
    (continuous_fst.fst.matrix_mulVec continuous_snd).add continuous_fst.snd
  let K := F '' (range γ ×ˢ B)
  have hk : IsCompact K := ((isCompact_range γ.continuous).prod hc).image hF
  have hsub : K ⊆ interior {q | corridor M q} := by
    rintro _ ⟨⟨_,p⟩,⟨⟨s,rfl⟩,hp⟩,rfl⟩
    exact hi s p hp
  obtain ⟨δ,hδ,hcover⟩ := hk.exists_cthickening_subset_open isOpen_interior hsub
  let r := min (δ/3) (1/4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hl : 3*r ≤ δ := by linarith [show r ≤ δ/3 from min_le_left _ _]
  refine ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (by norm_num),protect_cuts_pos hM hr ha hz ?_⟩
  refine ⟨γ,?_⟩
  intro s
  refine ⟨(hγ s).1,?_⟩
  intro p hp x y z a b c d e f
  have hh : applyPose (γ s) p ∈ K := ⟨(γ s,p),⟨mem_range_self _,hp⟩,rfl⟩
  exact interior_subset (hcover (mem_cthickening_of_dist_le _ _ _ _ hh
    ((cube_dist (by positivity) a b c d e f).trans hl)))

lemma entry_arm (hM : 6 ≤ M) {p : P} (hp : corridor M p) (hx : p 0 < 0) : inlet p :=
  entry_arm_pos (by linarith) hp hx

lemma exit_arm (hM : 6 ≤ M) {p : P} (hp : corridor M p) (hy : M+1 ≤ p 1) : outlet M p :=
  exit_arm_pos (by linarith) hp hy

theorem protect_cuts (hM : 6 ≤ M) (hr : 0 < r)
    (ha : enters B g) (hz : exits M B t) (path : JoinedIn (guard M (3*r) B) g t) :
    passes M r B :=
  protect_cuts_pos (by linarith) hr ha hz path

lemma interior_passes (hM : 6 ≤ M) (hc : IsCompact B)
    (ha : enters B g) (hz : exits M B t)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B)
    (hi : ∀ s p, p ∈ B → applyPose (γ s) p ∈ interior {q | corridor M q}) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ passes M r B :=
  interior_passes_pos (by linarith) hc ha hz γ hγ hi

def openVolumes (M : ℝ) : Set ℝ :=
  {v | ∃ B : Set P, IsCompact B ∧ IsConnected B ∧ vol B = v ∧
    ∃ g t, enters B g ∧ exits M B t ∧ ∃ γ : Path g t, (∀ s, γ s ∈ legal M B) ∧
      ∀ s p, p ∈ B → applyPose (γ s) p ∈ interior {q | corridor M q}}

lemma at_center {p : P} {F : P → Prop} (hr : 0 ≤ r) (h : safe r F p) : F p := by
  have e : (![p 0,p 1,p 2] : P) = p := by funext i; fin_cases i <;> rfl
  have hh := h (p 0) (p 1) (p 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  rwa [e] at hh

lemma in_open {p : P} (hr : 0 < r) (h : safe r (corridor M) p) :
    p ∈ interior {q | corridor M q} := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩
  intro q hq
  have bound (i : Fin 3) : p i-r ≤ q i ∧ q i ≤ p i+r := by
    have a := (dist_pi_lt_iff hr).mp (mem_ball.mp hq) i
    rw [Real.dist_eq,abs_lt] at a
    constructor <;> linarith
  have e : (![q 0,q 1,q 2] : P) = q := by funext i; fin_cases i <;> rfl
  have hh := h (q 0) (q 1) (q 2) (bound 0).1 (bound 0).2 (bound 1).1 (bound 1).2
    (bound 2).1 (bound 2).2
  rwa [e] at hh

theorem open_iff_robust (hM : 0 < M) : openVolumes M = robustVolumes M := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,hv,g,t,ha,hz,γ,hγ,hi⟩
    obtain ⟨r,hr,hr',h⟩ := interior_passes_pos hM hc ha hz γ hγ hi
    exact ⟨r,hr,hr',B,hc,hb,h,hv⟩
  · rintro ⟨r,hr,_,B,hc,hb,⟨g,t,ha,hz,⟨γ,hγ⟩⟩,hv⟩
    refine ⟨B,hc,hb,hv,g,t,fun p hp => at_center hr.le (ha p hp),
      fun p hp => (at_center hr.le (hz p hp)).1,γ,?_,?_⟩
    · exact fun s => ⟨(hγ s).1,fun p hp => at_center hr.le ((hγ s).2 p hp)⟩
    · exact fun s p hp => in_open hr ((hγ s).2 p hp)

theorem open_interval (hM : 6 ≤ M) :
    openVolumes M = Ico 0 (6 - ∑' k, summand k) := by
  rw [open_iff_robust (by linarith),robust_interval hM]

theorem wall_contact (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : vol B = 6 - ∑' k, summand k) (ha : enters B g) (hz : exits M B t)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s p, p ∈ B ∧ applyPose (γ s) p ∈ frontier {q | corridor M q} := by
  by_contra! no
  have hi (s) (p : P) (hp : p ∈ B) : applyPose (γ s) p ∈ interior {q | corridor M q} := by
    by_contra hn
    exact no s p hp ⟨subset_closure ((hγ s).2 p hp),hn⟩
  have hh : vol B ∈ openVolumes M := ⟨B,hc,hb,rfl,g,t,ha,hz,γ,hγ,hi⟩
  rw [open_interval hM,hv] at hh
  exact lt_irrefl _ hh.2

end
end OrourkeSofa.Remote.Clearance
