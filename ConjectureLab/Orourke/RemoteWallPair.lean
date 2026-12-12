module

public import ConjectureLab.Orourke.RemoteOpposition

/-!
# A simultaneous pair of opposed wall contacts

The size of a gap is the sum of the two face scores at a common pose
and coordinate, with separate material points allowed. Minimize over
times, coordinates and ordered pairs of material points. The value is
between zero and one for a passage with a strong exit.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Opposition

open Set Matrix Clearance Discrete

noncomputable section

abbrev Event := MatrixPose × P × P

def pairGap (M : ℝ) (i : Fin 3) (z : Event) : ℝ :=
  lower M (applyPose z.1 z.2.1) i + upper M (applyPose z.1 z.2.2) i

def leastAxis (M : ℝ) (z : Event) : ℝ :=
  min (pairGap M 0 z) (min (pairGap M 1 z) (pairGap M 2 z))

def faces (M : ℝ) (p q : P) : Prop :=
  (p 0 = 0 ∧ 1 ≤ p 1 ∧ q 0 = 1) ∨
  (p 1 = 0 ∧ q 1 = 1 ∧ q 0 ≤ 0) ∨
  (p 1 = M+1 ∧ 1 ≤ p 2 ∧ q 1 = M+2) ∨
  (p 2 = 0 ∧ q 2 = 1 ∧ q 1 ≤ M+1)

variable {M d : ℝ} {B : Set P} {g t : MatrixPose}

lemma pair_cont (M : ℝ) (i : Fin 3) : Continuous (pairGap M i) :=
  ((continuous_apply i).comp ((lower_cont M).comp
    (action_cont.comp (continuous_fst.prodMk continuous_snd.fst)))).add
    ((continuous_apply i).comp ((upper_cont M).comp
      (action_cont.comp (continuous_fst.prodMk continuous_snd.snd))))

lemma min_cont (M : ℝ) : Continuous (leastAxis M) :=
  (pair_cont M 0).min ((pair_cont M 1).min (pair_cont M 2))

lemma least_le (M : ℝ) (z : Event) (i : Fin 3) : leastAxis M z ≤ pairGap M i z := by
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma least_eq (M : ℝ) (z : Event) : ∃ i : Fin 3, leastAxis M z = pairGap M i z := by
  unfold leastAxis
  rcases min_choice (pairGap M 0 z) (min (pairGap M 1 z) (pairGap M 2 z)) with h|h
  · exact ⟨0,h⟩
  rcases min_choice (pairGap M 1 z) (pairGap M 2 z) with e|e
  · exact ⟨1,h.trans e⟩
  · exact ⟨2,h.trans e⟩

theorem trace_bound (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ p ∈ B, 1 ≤ applyPose t p 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B)
    (hgap : ∀ s x, x ∈ B → ∀ y ∈ B, ∀ i, d ≤ pairGap M i (γ s,x,y))
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    vol B ≤ (1-d)^3 * (6 - ∑' k, summand k) := by
  by_cases hd₀ : d = 0
  · rw [hd₀,sub_zero,one_pow,one_mul]
    exact integer_upper hM hc hb ⟨g,t,ha,hz,γ,hγ⟩
  let C := {u : ℝ | vol B ≤ (1-u)^3 * (6 - ∑' k, summand k)}
  have closed : IsClosed C := isClosed_le continuous_const (by fun_prop)
  have incl : Ico 0 d ⊆ C := by
    intro u hu
    have hr : 0 ≤ u/2 := div_nonneg hu.1 (by norm_num)
    have hr' : u/2 < 1/2 := by linarith [hu.2]
    have h : passesApart M (u/2) B := by
      refine ⟨g,t,ha,hz,hs,γ,?_⟩
      intro s
      refine ⟨hγ s,?_⟩
      intro x hx y hy i
      exact le_trans (by linarith [hu.2]) (hgap s x hx y hy i)
    change vol B ≤ (1-u)^3 * (6 - ∑' k, summand k)
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      opposed_bound hM hr hr' hc hb h
  have he := closure_minimal incl closed
  rw [closure_Ico (Ne.symm hd₀)] at he
  exact he ⟨hd,le_rfl⟩

theorem minimum_pair (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ p ∈ B, 1 ≤ applyPose t p 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s x y i, x ∈ B ∧ y ∈ B ∧
      (∀ u a, a ∈ B → ∀ b ∈ B, ∀ j, pairGap M i (γ s,x,y) ≤ pairGap M j (γ u,a,b)) ∧
      0 ≤ pairGap M i (γ s,x,y) ∧ pairGap M i (γ s,x,y) ≤ 1 ∧
      vol B ≤ (1-pairGap M i (γ s,x,y))^3 * (6 - ∑' k, summand k) := by
  obtain ⟨p,hp⟩ := hb.nonempty
  have cp := (isCompact_range γ.continuous).prod (hc.prod hc)
  obtain ⟨⟨_,x,y⟩,⟨⟨s,rfl⟩,hx,hy⟩,hm⟩ :=
    cp.exists_isMinOn ⟨(γ 0,p,p),mem_range_self _,hp,hp⟩ (min_cont M).continuousOn
  obtain ⟨i,hi⟩ := least_eq M (γ s,x,y)
  have hgap (u) (a : P) (ha : a ∈ B) (b : P) (hb : b ∈ B) (j) :
      pairGap M i (γ s,x,y) ≤ pairGap M j (γ u,a,b) := by
    rw [← hi]
    exact le_trans (hm (show (γ u,a,b) ∈ range γ ×ˢ B ×ˢ B from
      ⟨mem_range_self _,ha,hb⟩)) (least_le _ _ _)
  have hd := add_nonneg (nonnegative hM ((hγ s).2 x hx) i).1
    (nonnegative hM ((hγ s).2 y hy) i).2
  have hd' : pairGap M i (γ s,x,y) ≤ 1 := by
    refine (hgap 0 p hp p hp 2).trans ?_
    rw [Path.source]
    obtain ⟨_,_,a,_,b⟩ := ha p hp
    change applyPose g p 2 + max |1-applyPose g p 2| (applyPose g p 1-(M+1)) ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr b), max_eq_left (by linarith)]
    linarith
  exact ⟨s,x,y,i,hx,hy,hgap,hd,hd',trace_bound hM hc hb ha hz hs γ hγ hgap hd hd'⟩

lemma zero_face {x y : ℝ} (h : max |x| y ≤ 0) : x = 0 ∧ y ≤ 0 :=
  ⟨abs_eq_zero.mp (le_antisymm (max_le_iff.mp h).1 (abs_nonneg _)),(max_le_iff.mp h).2⟩

lemma faces_of_zero (hM : 6 ≤ M) {p q : P} (hp : corridor M p) (hq : corridor M q)
    (hd : sqDist p q ≤ 33) {i : Fin 3}
    (h : lower M p i + upper M q i = 0) : faces M p q := by
  have h₀ : lower M p i ≤ 0 := by linarith [(nonnegative hM hq i).2]
  have h₁ : upper M q i ≤ 0 := by linarith [(nonnegative hM hp i).1]
  obtain ⟨_,py,_,pz,_⟩ := (corridor_iff hM _).mp hp
  obtain ⟨qx,_,qy,_,_⟩ := (corridor_iff hM _).mp hq
  fin_cases i
  · change max |p 0| (1-p 1) ≤ 0 at h₀
    change 1-q 0 ≤ 0 at h₁
    obtain ⟨a,b⟩ := zero_face h₀
    exact Or.inl ⟨a,by linarith,by linarith⟩
  · change min (p 1) (max |p 1-(M+1)| (1-p 2)) ≤ 0 at h₀
    change min (M+2-q 1) (max |1-q 1| (q 0)) ≤ 0 at h₁
    rcases min_le_iff.mp h₀ with a|a <;> rcases min_le_iff.mp h₁ with b|b
    · have hh := height_bound (show sqDist p q ≤ 35 by linarith)
      linarith
    · obtain ⟨c,d⟩ := zero_face b
      exact Or.inr (Or.inl ⟨by linarith,by linarith,d⟩)
    · obtain ⟨c,d⟩ := zero_face a
      exact Or.inr (Or.inr (Or.inl ⟨by linarith,by linarith,by linarith⟩))
    · have hh := height_bound (show sqDist q p ≤ 35 by rw [sqDist_symm]; linarith)
      linarith [(zero_face a).1,(zero_face b).1]
  · change p 2 ≤ 0 at h₀
    change max |1-q 2| (q 1-(M+1)) ≤ 0 at h₁
    obtain ⟨a,b⟩ := zero_face h₁
    exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith,by linarith⟩))

lemma world_dist (hg : g.1 ∈ SO) (x y : P) :
    sqDist (applyPose g x) (applyPose g y) = sqDist x y := by
  rw [← rotation_rigid hg x y]
  simp [applyPose,sqDist]

lemma unit_pair {p q : P} (h : faces M p q) :
    ∃ i : Fin 3, q i - p i = 1 := by
  rcases h with ⟨a,_,b⟩|⟨a,b,_⟩|⟨a,_,b⟩|⟨a,b,_⟩
  · exact ⟨0,by linarith⟩
  · exact ⟨1,by linarith⟩
  · exact ⟨1,by linarith⟩
  · exact ⟨2,by linarith⟩

theorem opposed_contacts (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : vol B = 6 - ∑' k, summand k)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ p ∈ B, 1 ≤ applyPose t p 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    ∃ s x y, x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ faces M (applyPose (γ s) x) (applyPose (γ s) y) := by
  obtain ⟨s,x,y,i,hx,hy,_,hl,hu,bound⟩ := minimum_pair hM hc hb ha hz hs γ hγ
  have hd : pairGap M i (γ s,x,y) = 0 := by
    by_contra h
    have hlt : (1-pairGap M i (γ s,x,y))^3 < 1 :=
      pow_lt_one₀ (sub_nonneg.mpr hu) (sub_lt_self 1 (lt_of_le_of_ne hl (Ne.symm h))) (by decide)
    rw [hv] at bound
    exact not_lt.mpr bound (mul_lt_of_lt_one_left (positive_value hM) hlt)
  have dist := physical_diameter hM hc hb (show travels M B from ⟨g,t,ha,hz,γ,hγ⟩) x hx y hy
  rw [← world_dist (hγ s).1 x y] at dist
  have f := faces_of_zero hM ((hγ s).2 x hx) ((hγ s).2 y hy) dist (i:=i) hd
  refine ⟨s,x,y,hx,hy,?_,f⟩
  obtain ⟨j,hj⟩ := unit_pair f
  intro e
  rw [e,sub_self] at hj
  exact zero_ne_one hj

/-- If the stop is in the weak outlet, the additional contact can
occur during the final axial slide. The only extra possibility is a
full y span already present at that stop. -/
theorem weak_alternative (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hv : vol B = 6 - ∑' k, summand k)
    (ha : enters B g) (hz : exits M B t)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B) :
    (∃ s x y, x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ faces M (applyPose (γ s) x) (applyPose (γ s) y)) ∨
    (∃ x ∈ B, ∃ y ∈ B, applyPose t x 1 = M+1 ∧ applyPose t y 1 = M+2) := by
  let K := legal M B ∩ (range γ ∪ slide t '' unitInterval)
  have path : JoinedIn K g (slide t 1) := by
    have j : JoinedIn K g t := ⟨γ,fun s => ⟨hγ s,Or.inl (mem_range_self _)⟩⟩
    refine j.trans (JoinedIn.ofLine (slide_cont _).continuousOn (slide_zero t) rfl ?_)
    rintro _ ⟨s,hs,rfl⟩
    have ht : t ∈ legal M B := by simpa using hγ 1
    exact ⟨⟨ht.1,fun p hp => Or.inr (Or.inr (slide_exit hz hs.1 p hp))⟩,
      Or.inr (mem_image_of_mem _ hs)⟩
  have beyond : ∀ x ∈ B, 1 ≤ applyPose (slide t 1) x 2 := by
    intro x hx
    rw [slide_z]
    exact le_add_of_nonneg_left (hz x hx).2.2.2.2
  obtain ⟨s,x,y,hx,hy,hne,hf⟩ := opposed_contacts hM hc hb hv ha (slide_exit hz zero_le_one)
    beyond path.somePath (fun s => (path.somePath_mem s).1)
  rcases (path.somePath_mem s).2 with ⟨u,hu⟩|⟨u,hu,e⟩
  · exact Or.inl ⟨u,x,y,hx,hy,hne,by rwa [hu]⟩
  rw [← e] at hf
  have atEnd (h : faces M (applyPose t x) (applyPose t y)) :
      ∃ a p q, p ∈ B ∧ q ∈ B ∧ p ≠ q ∧ faces M (applyPose (γ a) p) (applyPose (γ a) q) :=
    ⟨1,x,y,hx,hy,hne,by rwa [Path.target]⟩
  rcases hf with h|h|h|h
  · exact Or.inl (atEnd (Or.inl h))
  · exact Or.inl (atEnd (Or.inr (Or.inl h)))
  · exact Or.inr ⟨x,hx,y,hy,h.1,h.2.2⟩
  · have h₀ := h.1
    rw [slide_z] at h₀
    have eq : u = 0 := by linarith [hu.1,(hz x hx).2.2.2.2]
    have f : faces M (applyPose (slide t u) x) (applyPose (slide t u) y) :=
      Or.inr (Or.inr (Or.inr h))
    rw [eq,slide_zero] at f
    exact Or.inl (atEnd f)

end
end OrourkeSofa.Remote.Opposition
