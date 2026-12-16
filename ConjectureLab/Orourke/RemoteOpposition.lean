module

public import ConjectureLab.Orourke.RemoteWallContact

/-!
# Opposite wall clearances at a common time

Each point has three pairs of scores. For each direction the scores
are the distances in maximum norm to the corresponding faces, including
the portions of the inner walls that actually bound the corridor.
A continuous translation distributes the total gap between the two sides.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Opposition

open Set Matrix Clearance Discrete

noncomputable section

def lower (M : ℝ) (p : P) : P :=
  ![max |p 0| (1-p 1), min (p 1) (max |p 1-(M+1)| (1-p 2)), p 2]

def upper (M : ℝ) (p : P) : P :=
  ![1-p 0, min (M+2-p 1) (max |1-p 1| (p 0)), max |1-p 2| (p 1-(M+1))]

def spaced (M r : ℝ) (B : Set P) : Set MatrixPose :=
  {g | g ∈ legal M B ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ i,
    2*r ≤ lower M (applyPose g x) i + upper M (applyPose g y) i}

def passesApart (M r : ℝ) (B : Set P) : Prop :=
  ∃ g t, enters B g ∧ exits M B t ∧ (∀ p ∈ B, 1 ≤ applyPose t p 2) ∧
    JoinedIn (spaced M r B) g t

def adjusted (M r : ℝ) (p v : P) : Prop :=
  ∀ i, r ≤ lower M p i + v i ∧ r ≤ upper M p i - v i

variable {M r : ℝ} {B : Set P} {p v : P} {g t : MatrixPose}

lemma lower_cont (M : ℝ) : Continuous (lower M) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : P => max |p 0| (1-p 1))
    fun_prop
  · change Continuous (fun p : P => min (p 1) (max |p 1-(M+1)| (1-p 2)))
    fun_prop
  · exact continuous_apply 2

lemma upper_cont (M : ℝ) : Continuous (upper M) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : P => 1-p 0)
    fun_prop
  · change Continuous (fun p : P => min (M+2-p 1) (max |1-p 1| (p 0)))
    fun_prop
  · change Continuous (fun p : P => max |1-p 2| (p 1-(M+1)))
    fun_prop

lemma nonnegative_pos (hM : 0 < M) (h : corridor M p) (i : Fin 3) :
    0 ≤ lower M p i ∧ 0 ≤ upper M p i := by
  obtain ⟨x,y,y',z,_⟩ := (corridor_iff_pos hM p).mp h
  fin_cases i
  · exact ⟨le_max_of_le_left (abs_nonneg _),sub_nonneg.mpr x⟩
  · exact ⟨le_min y (le_max_of_le_left (abs_nonneg _)),
      le_min (sub_nonneg.mpr y') (le_max_of_le_left (abs_nonneg _))⟩
  · exact ⟨z,le_max_of_le_left (abs_nonneg _)⟩

lemma gate {a b u v : ℝ} (h : 0 ≤ a ∨ 0 ≤ b)
    (ha : r ≤ max |a| b + u) (hb : r ≤ max |b| a + v) :
    r ≤ a+u ∨ r ≤ b+v := by
  rcases le_total b a with e|e
  · have hx : 0 ≤ a := h.elim id (fun h' => h'.trans e)
    rw [abs_of_nonneg hx,max_eq_left e] at ha
    exact Or.inl ha
  · have hx : 0 ≤ b := h.elim (fun h' => h'.trans e) id
    rw [abs_of_nonneg hx,max_eq_left e] at hb
    exact Or.inr hb

lemma split_y (h : adjusted M r p v) :
    r ≤ p 1 + v 1 ∧ r ≤ max |p 1-(M+1)| (1-p 2) + v 1 ∧
    r ≤ M+2-p 1 - v 1 ∧ r ≤ max |1-p 1| (p 0) - v 1 := by
  obtain ⟨a,b⟩ := h 1
  change r ≤ min (p 1) (max |p 1-(M+1)| (1-p 2)) + v 1 at a
  change r ≤ min (M+2-p 1) (max |1-p 1| (p 0)) - v 1 at b
  exact ⟨a.trans (add_le_add (min_le_left _ _) le_rfl),
    a.trans (add_le_add (min_le_right _ _) le_rfl),
    b.trans (sub_le_sub (min_le_left _ _) le_rfl),
    b.trans (sub_le_sub (min_le_right _ _) le_rfl)⟩

lemma safe_shift_pos (hM : 0 < M) (hp : corridor M p) (h : adjusted M r p v) :
    safe r (corridor M) (p+v) := by
  obtain ⟨_,_,_,_,l,u⟩ := (corridor_iff_pos hM _).mp hp
  obtain ⟨y,a,z,b⟩ := split_y h
  have left : r ≤ p 0+v 0 ∨ r ≤ 1-p 1+ -v 1 :=
    gate (l.imp_right sub_nonneg.mpr) (h 0).1 (by rw [← sub_eq_add_neg]; exact b)
  have right : r ≤ p 1-(M+1)+v 1 ∨ r ≤ 1-p 2+ -v 2 :=
    gate (u.imp sub_nonneg.mpr sub_nonneg.mpr) a (by rw [← sub_eq_add_neg]; exact (h 2).2)
  have x : r ≤ 1-p 0-v 0 := (h 0).2
  have t : r ≤ p 2+v 2 := (h 2).1
  intro X Y Z x₀ x₁ y₀ y₁ z₀ z₁
  simp only [Pi.add_apply] at x₀ x₁ y₀ y₁ z₀ z₁
  apply (corridor_iff_pos hM _).mpr
  change Translation.Fits M X Y Z
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · exact left.imp (fun v => by linarith) (fun v => by linarith)
  · exact right.imp (fun v => by linarith) (fun v => by linarith)

def lowScore (M : ℝ) (B : Set P) (g : MatrixPose) (i : Fin 3) : ℝ :=
  sInf ((fun x => lower M (applyPose g x) i) '' B)

def moveBy (M r : ℝ) (B : Set P) (g : MatrixPose) : P :=
  fun i => max (-r) (r - lowScore M B g i)

def corrected (M r : ℝ) (B : Set P) (g : MatrixPose) : MatrixPose :=
  (g.1,g.2 + moveBy M r B g)

lemma action_cont : Continuous (fun z : MatrixPose × P => applyPose z.1 z.2) :=
  (continuous_fst.fst.matrix_mulVec continuous_snd).add continuous_fst.snd

lemma score_cont (M : ℝ) (hc : IsCompact B) (i : Fin 3) :
    Continuous (fun g => lowScore M B g i) :=
  hc.continuous_sInf (f:=fun g x => lower M (applyPose g x) i)
    ((continuous_apply i).comp ((lower_cont M).comp action_cont))

lemma corrected_cont (M r : ℝ) (hc : IsCompact B) : Continuous (corrected M r B) :=
  continuous_fst.prodMk (continuous_snd.add (continuous_pi (fun i =>
    continuous_const.max (continuous_const.sub (score_cont M hc i)))))

lemma corrected_apply (M r : ℝ) (B : Set P) (g : MatrixPose) (x : P) :
    applyPose (corrected M r B g) x = applyPose g x + moveBy M r B g := by
  simp only [corrected,applyPose,add_assoc]

lemma balance_pos (hM : 0 < M) (hr : 0 ≤ r) (hc : IsCompact B)
    (hg : g ∈ spaced M r B) {x : P} (hx : x ∈ B) :
    adjusted M r (applyPose g x) (moveBy M r B g) ∧
    ∀ i, -r ≤ moveBy M r B g i ∧ moveBy M r B g i ≤ r := by
  have aux (i : Fin 3) : r ≤ lower M (applyPose g x) i + moveBy M r B g i ∧
      r ≤ upper M (applyPose g x) i - moveBy M r B g i ∧
      -r ≤ moveBy M r B g i ∧ moveBy M r B g i ≤ r := by
    have hh : IsCompact ((fun p => lower M (applyPose g p) i) '' B) :=
      hc.image ((continuous_apply i).comp ((lower_cont M).comp
        (action_cont.comp (continuous_const.prodMk continuous_id))))
    obtain ⟨y,hy,he⟩ := hh.sInf_mem ((show B.Nonempty from ⟨x,hx⟩).image _)
    change lower M (applyPose g y) i = lowScore M B g i at he
    have hl : lowScore M B g i ≤ lower M (applyPose g x) i :=
      csInf_le hh.bddBelow ⟨x,hx,rfl⟩
    have hn : 0 ≤ lowScore M B g i := he ▸ (nonnegative_pos hM (hg.1.2 y hy) i).1
    have hu := (nonnegative_pos hM (hg.1.2 x hx) i).2
    have hsum := hg.2 y hy x hx i
    rw [he] at hsum
    unfold moveBy
    have low := le_max_right (-r) (r-lowScore M B g i)
    refine ⟨by linarith,?_,le_max_left _ _,max_le (by linarith) (by linarith)⟩
    rw [le_sub_comm]
    exact max_le (by linarith) (by linarith)
  exact ⟨fun i => ⟨(aux i).1,(aux i).2.1⟩,fun i => (aux i).2.2⟩

theorem corrected_guard_pos (hM : 0 < M) (hr : 0 ≤ r) (hc : IsCompact B)
    (hg : g ∈ spaced M r B) : corrected M r B g ∈ guard M r B := by
  refine ⟨hg.1.1,?_⟩
  intro p hp
  rw [corrected_apply]
  exact safe_shift_pos hM (hg.1.2 p hp) (balance_pos hM hr hc hg hp).1

def firstArm (s : ℝ) (q : P) :=
  q 0 ≤ 1-s ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1

lemma adjust_entry_pos (hM : 0 < M) (ha : inlet p) (h : adjusted M r p v) :
    safe r (firstArm 0) (p+v) := by
  obtain ⟨a,_,_,b⟩ := split_y h
  obtain ⟨x,y,y',z,z'⟩ := ha
  rw [abs_of_nonneg (sub_nonneg.mpr y'),max_eq_left (by linarith)] at b
  have c : r ≤ 1-p 0-v 0 := (h 0).2
  have d : r ≤ p 2+v 2 := (h 2).1
  have e : r ≤ max |1-p 2| (p 1-(M+1))-v 2 := (h 2).2
  rw [abs_of_nonneg (sub_nonneg.mpr z'),max_eq_left (by linarith)] at e
  intro X Y Z _ x₁ y₀ y₁ z₀ z₁
  simp only [Pi.add_apply] at x₁ y₀ y₁ z₀ z₁
  change X ≤ 1-0 ∧ 0 ≤ Y ∧ Y ≤ 1 ∧ 0 ≤ Z ∧ Z ≤ 1
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma adjust_exit_pos (hM : 0 < M) (hz : outlet M p) (hs : 1 ≤ p 2)
    (h : adjusted M r p v) : safe r (outlet M) (p+v) := by
  obtain ⟨_,a,b,_⟩ := split_y h
  obtain ⟨x,_,y,_,_⟩ := hz
  have c : r ≤ max |p 0| (1-p 1)+v 0 := (h 0).1
  have d : r ≤ 1-p 0-v 0 := (h 0).2
  have e : r ≤ p 2+v 2 := (h 2).1
  rw [abs_of_nonneg (sub_nonneg.mpr y),max_eq_left (by linarith)] at a
  rw [abs_of_nonneg x,max_eq_left (by linarith)] at c
  intro X Y Z x₀ x₁ y₀ y₁ z₀ _
  simp only [Pi.add_apply] at x₀ x₁ y₀ y₁ z₀
  change 0 ≤ X ∧ X ≤ 1 ∧ M+1 ≤ Y ∧ Y ≤ M+2 ∧ 0 ≤ Z
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma first_slide_pos (hM : 0 < M) (hg : g.1 ∈ SO)
    (ha : ∀ p ∈ B, safe r (firstArm 0) (applyPose g p)) :
    JoinedIn (guard M r B) g (back g 1) ∧
      ∀ p ∈ B, safe r inlet (applyPose (back g 1) p) := by
  have step (s : ℝ) (p : P) (hp : p ∈ B) : safe r (firstArm s) (applyPose (back g s) p) := by
    have ey : applyPose (back g s) p 1 = applyPose g p 1 := rfl
    have ez : applyPose (back g s) p 2 = applyPose g p 2 := rfl
    unfold safe
    rw [back_x,ey,ez]
    intro x y z x₀ x₁ y₀ y₁ z₀ z₁
    obtain ⟨a,b⟩ := ha p hp (x+s) y z (by linarith) (by linarith) y₀ y₁ z₀ z₁
    change x+s ≤ 1-0 at a
    exact ⟨show x ≤ 1-s by linarith,b⟩
  refine ⟨JoinedIn.ofLine (back_cont g).continuousOn (back_zero _) rfl ?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨hg,?_⟩
    intro p hp
    refine safe_mono (step s p hp) ?_
    rintro q ⟨x,y,y',z,z'⟩
    rcases le_total (q 0) 0 with a|a
    · exact Or.inl ⟨a,y,y',z,z'⟩
    · exact Or.inr (Or.inl ⟨a,by linarith [hs.1],y,by linarith,z,z'⟩)
  · intro p hp
    exact safe_mono (step 1 p hp) (fun _ h => ⟨h.1.trans (by linarith),h.2⟩)

theorem redistribute_pos (hM : 0 < M) (hr : 0 ≤ r) (hc : IsCompact B)
    (h : passesApart M r B) : passes M r B := by
  obtain ⟨g,t,ha,hz,hs,path⟩ := h
  have hg : g ∈ spaced M r B := by simpa using path.somePath_mem 0
  have ht : t ∈ spaced M r B := by simpa using path.somePath_mem 1
  have hin : ∀ x ∈ B, safe r (firstArm 0) (applyPose (corrected M r B g) x) := by
    intro x hx
    rw [corrected_apply]
    exact adjust_entry_pos hM (ha x hx) (balance_pos hM hr hc hg hx).1
  have hout : ∀ x ∈ B, safe r (outlet M) (applyPose (corrected M r B t) x) := by
    intro x hx
    rw [corrected_apply]
    exact adjust_exit_pos hM (hz x hx) (hs x hx) (balance_pos hM hr hc ht hx).1
  obtain ⟨a,b⟩ := first_slide_pos hM (corrected_guard_pos hM hr hc hg).1 hin
  obtain ⟨c,d⟩ := slide_protected (corrected_guard_pos hM hr hc ht).1 hout
  refine ⟨_,_,b,d,a.symm.trans (JoinedIn.trans ?_ c)⟩
  refine (path.map (corrected_cont M r hc).continuousOn).mono ?_
  rintro _ ⟨u,hu,rfl⟩
  exact corrected_guard_pos hM hr hc hu

lemma safe_scores_pos (hM : 0 < M) (hr : 0 ≤ r) (h : safe r (corridor M) p) (i : Fin 3) :
    r ≤ lower M p i ∧ r ≤ upper M p i := by
  have hl : Translation.Fits M (p 0-r) (p 1+r) (p 2-r) :=
    (corridor_iff_pos hM _).mp (h _ _ _ le_rfl (by linarith) (by linarith) le_rfl le_rfl
      (by linarith))
  have hu : Translation.Fits M (p 0+r) (p 1-r) (p 2+r) :=
    (corridor_iff_pos hM _).mp (h _ _ _ (by linarith) le_rfl le_rfl (by linarith)
      (by linarith) le_rfl)
  obtain ⟨_,_,y',z,l,_⟩ := hl
  obtain ⟨x,y,_,_,_,u⟩ := hu
  have a : r ≤ max (p 0) (1-p 1) :=
    l.elim (fun h' => le_max_of_le_left (by linarith))
      (fun h' => le_max_of_le_right (by linarith))
  have b : r ≤ max (p 1-(M+1)) (1-p 2) :=
    u.elim (fun h' => le_max_of_le_left (by linarith))
      (fun h' => le_max_of_le_right (by linarith))
  fin_cases i
  · exact ⟨a.trans (max_le_max (le_abs_self _) le_rfl),show r ≤ 1-p 0 by linarith⟩
  · rw [max_comm] at a
    exact ⟨le_min (show r ≤ p 1 by linarith) (b.trans (max_le_max (le_abs_self _) le_rfl)),
      le_min (show r ≤ M+2-p 1 by linarith) (a.trans (max_le_max (le_abs_self _) le_rfl))⟩
  · rw [max_comm] at b
    exact ⟨show r ≤ p 2 by linarith,b.trans (max_le_max (le_abs_self _) le_rfl)⟩

theorem spaced_iff_pos (hM : 0 < M) (hr : 0 ≤ r) (hc : IsCompact B) :
    passesApart M r B ↔ passes M r B := by
  refine ⟨redistribute_pos hM hr hc,?_⟩
  rintro ⟨g,t,ha,hz,path⟩
  refine ⟨g,t,fun x hx => at_center hr (ha x hx),fun x hx => (at_center hr (hz x hx)).1,
    fun x hx => (at_center hr (hz x hx)).2,path.mono ?_⟩
  intro s hs
  refine ⟨⟨hs.1,fun x hx => at_center hr (hs.2 x hx)⟩,?_⟩
  intro x hx y hy i
  rw [two_mul]
  exact add_le_add (safe_scores_pos hM hr (hs.2 x hx) i).1 (safe_scores_pos hM hr (hs.2 y hy) i).2

def spacedVolumes (M r : ℝ) : Set ℝ :=
  {v | ∃ B, IsCompact B ∧ IsConnected B ∧ passesApart M r B ∧ vol B = v}

theorem spaced_volumes_pos (hM : 0 < M) (hr : 0 ≤ r) :
    spacedVolumes M r = volumesAt M r := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,h,hv⟩
    exact ⟨B,hc,hb,(spaced_iff_pos hM hr hc).mp h,hv⟩
  · rintro ⟨B,hc,hb,h,hv⟩
    exact ⟨B,hc,hb,(spaced_iff_pos hM hr hc).mpr h,hv⟩

lemma nonnegative (hM : 6 ≤ M) (h : corridor M p) (i : Fin 3) :
    0 ≤ lower M p i ∧ 0 ≤ upper M p i :=
  nonnegative_pos (by linarith) h i

lemma safe_shift (hM : 6 ≤ M) (hp : corridor M p) (h : adjusted M r p v) :
    safe r (corridor M) (p+v) :=
  safe_shift_pos (by linarith) hp h

lemma balance (hM : 6 ≤ M) (hr : 0 ≤ r) (hc : IsCompact B)
    (hg : g ∈ spaced M r B) {x : P} (hx : x ∈ B) :
    adjusted M r (applyPose g x) (moveBy M r B g) ∧
    ∀ i, -r ≤ moveBy M r B g i ∧ moveBy M r B g i ≤ r :=
  balance_pos (by linarith) hr hc hg hx

theorem corrected_guard (hM : 6 ≤ M) (hr : 0 ≤ r) (hc : IsCompact B)
    (hg : g ∈ spaced M r B) : corrected M r B g ∈ guard M r B :=
  corrected_guard_pos (by linarith) hr hc hg

lemma adjust_entry (hM : 6 ≤ M) (ha : inlet p) (h : adjusted M r p v) :
    safe r (firstArm 0) (p+v) :=
  adjust_entry_pos (by linarith) ha h

lemma adjust_exit (hM : 6 ≤ M) (hz : outlet M p) (hs : 1 ≤ p 2)
    (h : adjusted M r p v) : safe r (outlet M) (p+v) :=
  adjust_exit_pos (by linarith) hz hs h

lemma first_slide (hM : 6 ≤ M) (hg : g.1 ∈ SO)
    (ha : ∀ p ∈ B, safe r (firstArm 0) (applyPose g p)) :
    JoinedIn (guard M r B) g (back g 1) ∧
      ∀ p ∈ B, safe r inlet (applyPose (back g 1) p) :=
  first_slide_pos (by linarith) hg ha

theorem redistribute (hM : 6 ≤ M) (hr : 0 ≤ r) (hc : IsCompact B)
    (h : passesApart M r B) : passes M r B :=
  redistribute_pos (by linarith) hr hc h

lemma safe_scores (hM : 6 ≤ M) (hr : 0 ≤ r) (h : safe r (corridor M) p) (i : Fin 3) :
    r ≤ lower M p i ∧ r ≤ upper M p i :=
  safe_scores_pos (by linarith) hr h i

theorem spaced_iff (hM : 6 ≤ M) (hr : 0 ≤ r) (hc : IsCompact B) :
    passesApart M r B ↔ passes M r B :=
  spaced_iff_pos (by linarith) hr hc

theorem spaced_volumes (hM : 6 ≤ M) (hr : 0 ≤ r) :
    spacedVolumes M r = volumesAt M r :=
  spaced_volumes_pos (by linarith) hr

theorem spaced_lub (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r < 1/2) :
    IsLUB (spacedVolumes M r) ((1-2*r)^3 * (6 - ∑' k, summand k)) := by
  rw [spaced_volumes hM hr]
  exact protected_lub hM hr hr'

theorem opposed_bound (hM : 6 ≤ M) (hr : 0 ≤ r) (hr' : r < 1/2)
    (hc : IsCompact B) (hb : IsConnected B)
    (h : passesApart M r B) : vol B ≤ (1-2*r)^3 * (6 - ∑' k, summand k) :=
  (spaced_lub hM hr hr').1 ⟨B,hc,hb,h,rfl⟩

end
end OrourkeSofa.Remote.Opposition
