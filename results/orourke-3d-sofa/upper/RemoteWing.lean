import RemoteAxisTurns

/-!
# Three wall inequalities for the sharp diameter example

In the yaw plane the four vertices before rotation are
(0,0), (l,-d), (L-r,-d), (L,0). All lengths below are unscaled.
-/

namespace OrourkeSofa.Remote.Wing

noncomputable section

variable {t s L l r d : ℝ}

def floorGap (t l d : ℝ) := max 0 (d-l*t)

def Gates (t s L l r d : ℝ) : Prop :=
  floorGap t l d ≤ s ∧
  floorGap t l d + L*t ≤ (1+t)*s + d*(1+t^2) ∧
  (floorGap t l d + L*t)*(r-d*t) ≤ s*(r*(1+t)+d*(1-t))

theorem tangent {u v : ℝ} (hs : 0 < s) (sq : s^2 = 1+t^2) (unit : u^2+v^2 ≤ 1) :
    u+v*t ≤ s := by
  apply le_of_sq_le_sq _ hs.le
  nlinarith only [mul_le_mul_of_nonneg_right unit (by positivity : 0 ≤ 1+t^2),
    sq_nonneg (u*t-v),sq]

/-- Compare with a smaller slope a/b at the last edge. -/
theorem slope {A B a b z : ℝ} (ht : 0 ≤ t) (last : t ≤ 1) (hs : 0 ≤ s)
    (hr : 0 < r) (hb : 0 < b) (ha : 0 ≤ a) (rel : a*r ≤ d*b)
    (ma : 0 ≤ A) (mb : A ≤ B) (mz : z ≤ s) (den : 0 ≤ b-a*t)
    (est : B*(b-a*t) ≤ z*(b*(1+t)+a*(1-t))) :
    A*(r-d*t) ≤ s*(r*(1+t)+d*(1-t)) := by
  have w : 0 ≤ b*(1+t)+a*(1-t) :=
    add_nonneg (by positivity) (mul_nonneg ha (by linarith))
  have e := (mul_le_mul_of_nonneg_right mb den).trans
    (est.trans (mul_le_mul_of_nonneg_right mz w))
  apply le_of_mul_le_mul_right _ hb
  linarith only [mul_le_mul_of_nonneg_right e hr.le,
    mul_le_mul_of_nonneg_left rel (mul_nonneg ma ht),
    mul_le_mul_of_nonneg_left rel (mul_nonneg hs (by linarith : 0 ≤ 1-t))]

theorem start (ht : 0 ≤ t) (last : t ≤ 2/9) (hs : 0 < s) (sq : s^2 = 1+t^2)
    (lo : 0 ≤ L) (hl : 177/100 ≤ l) (lh : l ≤ 9/5)
    (hr : 0 < r) (rh : r ≤ 9/5) (len : L-l ≤ 79/20) :
    Gates t s L l r 1 := by
  have st : 1 ≤ s := by nlinarith [sq_nonneg t]
  have lt := mul_le_mul_of_nonneg_right lh ht
  have u : floorGap t l 1 = 1-l*t := max_eq_right (by linarith)
  have a : floorGap t l 1 + L*t ≤ 1+79/20*t := by
    rw [u]; linarith only [mul_le_mul_of_nonneg_right len ht]
  refine ⟨?_,a.trans ?_,slope ht (by linarith) hs.le hr
    (b:=9/5) (a:=1) (by norm_num) (by norm_num) (by linarith)
    (add_nonneg (le_max_left _ _) (mul_nonneg lo ht)) a st (by linarith) ?_⟩
  · rw [u]; nlinarith
  · nlinarith
  · nlinarith only [last, sq_nonneg (t-2/9)]

theorem change (yaw : t = 2/9) (hs : 0 < s) (sq : s^2 = 1+t^2)
    (lo : 0 ≤ L) (hl : 177/100 ≤ l) (lh : l ≤ 2) (hr : 0 < r) (rh : r ≤ 9/5)
    (len : L-l ≤ 79/20) (low : 1 ≤ d) (high : d ≤ 138/100)
    (better : 117/100 ≤ d → r ≤ 176/100 ∧ L-l ≤ 391/100) :
    Gates t s L l r d := by
  subst t
  have st : 128/125 ≤ s := by nlinarith
  have u : floorGap (2/9) l d = d-l*(2/9) := max_eq_right (by linarith)
  have h : 0 ≤ floorGap (2/9) l d + L*(2/9) := by rw [u]; linarith
  rw [Gates,u]
  rw [u] at h
  refine ⟨by linarith,by linarith,?_⟩
  rcases le_total d (117/100) with z|z
  · apply slope (a:=d) (b:=9/5) (B:=d+79/20*(2/9)) (by norm_num)
      (by norm_num) hs.le hr (by norm_num) (by linarith) (by nlinarith)
      h (by linarith) st (by linarith)
    nlinarith only [z,sq_nonneg (d-117/100)]
  · obtain ⟨v,w⟩ := better z
    apply slope (a:=d) (b:=176/100) (B:=d+391/100*(2/9)) (by norm_num)
      (by norm_num) hs.le hr (by norm_num) (by linarith) (by nlinarith)
      h (by linarith) st (by linarith)
    nlinarith only [high,sq_nonneg (d-138/100)]

theorem middle (ht : 2/9 ≤ t) (last : t ≤ 4/5) (hs : 0 < s) (sq : s^2 = 1+t^2)
    (lo : 0 ≤ L) (len : L ≤ 566/100) (width : L-l ≤ 384/100)
    (hl : 176/100 ≤ l) (hr : 0 < r) (rh : r ≤ 172/100)
    (low : 1377/1000 ≤ d) (high : d ≤ 138/100) :
    Gates t s L l r d := by
  have h : 0 ≤ t := by linarith
  have st : 1 ≤ s := by nlinarith [sq_nonneg t]
  have f := tangent (u:=95/100) (v:=31/100) hs sq (by norm_num)
  have c : 4/5*r ≤ d*1 := by linarith
  refine ⟨max_le (by linarith) (by nlinarith),?_,?_⟩
  · apply add_le_of_le_sub_right
    apply max_le
    · have e := tangent (u:=78/100) (v:=625/1000) hs sq (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right len h,
        mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1+t),
        mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ 1+t^2),
        sq_nonneg (t-4/5),last]
    · have e := tangent (u:=82/100) (v:=57/100) hs sq (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right width h,
        mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 1+t),
        mul_le_mul_of_nonneg_right low (sq_nonneg t),sq_nonneg (t-63/100),
        ht, last]
  · rcases le_total (d-l*t) 0 with z|z
    · rw [floorGap,max_eq_left z,zero_add]
      apply slope h (by linarith) hs.le hr (by norm_num) (by norm_num)
        c (mul_nonneg lo h) (mul_le_mul_of_nonneg_right len h) f (by linarith)
      nlinarith only [sq_nonneg (t-1/2),h]
    · rw [floorGap,max_eq_right z]
      have a : d-l*t+L*t ≤ 138/100+384/100*t := by
        linarith only [high,mul_le_mul_of_nonneg_right width h]
      apply slope h (by linarith) hs.le hr (by norm_num) (by norm_num)
        c (add_nonneg z (mul_nonneg lo h)) a f (by linarith)
      nlinarith only [sq_nonneg (t-8/25),ht,last]

theorem end_face (ht : 4/5 ≤ t) (last : t ≤ 1) (hs : 0 < s) (sq : s^2 = 1+t^2)
    (lo : 0 ≤ L) (len : L ≤ 566/100) (hl : 0 ≤ l) (rise : d ≤ l*(4/5))
    (hr : 0 < r) (rh : r ≤ 178/100) (low : 1377/1000 ≤ d)
    (endgame : t = 4/5 ∨ (L = 4*d ∧ d^2 = 2)) :
    Gates t s L l r d := by
  have h : 0 ≤ t := by linarith
  have st : 128/100 ≤ s := by nlinarith
  have f : floorGap t l d = 0 := max_eq_left (by nlinarith)
  rw [Gates,f,zero_add]
  refine ⟨hs.le,?_,?_⟩
  · rcases endgame with rfl|⟨rfl,e⟩
    · linarith
    · have b : 1+t ≤ d*s := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,e,sq]
        nlinarith [sq_nonneg (1-t)]
      have j : 4*d*t ≤ (1+t)*s + d*(1+t^2) := by
        apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
        nlinarith only [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ 1+t), e,
          congrArg (fun x => x*t) e,congrArg (fun x => x*t^2) e, sq_nonneg (1-t)]
      exact j
  · apply slope (a:=77/100) (b:=1) h last hs.le hr (by norm_num) (by norm_num)
      (by linarith) (mul_nonneg lo h) (mul_le_mul_of_nonneg_right len h) st (by linarith)
    nlinarith only [ht,sq_nonneg (t-4/5)]

#print axioms tangent
#print axioms slope
#print axioms start
#print axioms change
#print axioms middle
#print axioms end_face

end
end OrourkeSofa.Remote.Wing
