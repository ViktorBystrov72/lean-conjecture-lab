import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrourkeSofa

theorem active_cover_weight (s e d x z : ℝ) (hs : 0 ≤ s)
    (hm : s*(1+d)+2*e < 1) (h : -d ≤ x ∨ z ≤ 1+d) :
    0 < s*x+1-s-2*e ∨ 0 < 1-s*z-2*e := by
  rcases h with hx | hz
  · left
    have a := mul_le_mul_of_nonneg_left hx hs
    linarith
  · right
    have a := mul_le_mul_of_nonneg_left hz hs
    linarith

theorem slab_lift (M M' s e x y z t : ℝ)
    (hM : 0 ≤ M) (hM' : M ≤ M') (hs : 0 < s) (he : 0 ≤ e)
    (hmargin : s+2*e ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ 1) (hy : 0 ≤ y ∧ y ≤ M+2) (hz : 0 ≤ z)
    (hl : 0 ≤ x ∨ y ≤ 1) (hu : z ≤ 1 ∨ M+1 ≤ y)
    (left_switch : s*x+1-s-e < e → t = 0)
    (right_switch : 1-e < s*z+e → t = 1) :
    let x' := s*x+1-s-e
    let z' := s*z+e
    let y' := (1-t)*(s*y+e)+t*(s*(y-M-1)+M'+1+e)
    x' ≤ 1-e ∧ e ≤ y' ∧ y' ≤ M'+2-e ∧ e ≤ z' ∧
    (e ≤ x' ∨ y' ≤ 1-e) ∧ (z' ≤ 1-e ∨ M'+1+e ≤ y') := by
  dsimp
  have wx := mul_le_mul_of_nonneg_left hx hs.le
  have wz := mul_nonneg hs.le hz
  have yl : e ≤ s*y+e := by
    have := mul_nonneg hs.le hy.1
    linarith
  have sl := mul_nonneg (show 0 ≤ 1-s by linarith) hM
  have yl' : s*y+e ≤ M'+2-e := by
    have h := mul_le_mul_of_nonneg_left hy.2 hs.le
    nlinarith only [h, sl, hM', hmargin, he]
  have su := mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ M+1 by linarith)
  have yu : e ≤ s*(y-M-1)+M'+1+e := by nlinarith only [yl, su, hM']
  have yu' : s*(y-M-1)+M'+1+e ≤ M'+2-e := by
    have h := mul_le_mul_of_nonneg_left hy.2 hs.le
    nlinarith only [h, hmargin]
  have hfirst := mul_le_mul_of_nonneg_left yl (sub_nonneg.mpr ht')
  have hsecond := mul_le_mul_of_nonneg_left yu ht
  have hfirst' := mul_le_mul_of_nonneg_left yl' (sub_nonneg.mpr ht')
  have hsecond' := mul_le_mul_of_nonneg_left yu' ht
  refine ⟨by linarith, by nlinarith only [hfirst, hsecond],
          by nlinarith only [hfirst', hsecond'], by linarith, ?_, ?_⟩
  · by_cases a : e ≤ s*x+1-s-e
    · exact Or.inl a
    · have ht0 := left_switch (lt_of_not_ge a)
      right
      rw [ht0]
      rcases hl with hp | hp
      · have h := mul_nonneg hs.le hp
        linarith
      · have h := mul_le_mul_of_nonneg_left hp hs.le
        nlinarith only [h, hmargin]
  · by_cases b : s*z+e ≤ 1-e
    · exact Or.inl b
    · have ht1 := right_switch (lt_of_not_ge b)
      right
      rw [ht1]
      rcases hu with hp | hp
      · have h := mul_le_mul_of_nonneg_left hp hs.le
        linarith
      · have h := mul_nonneg hs.le (show 0 ≤ y-M-1 by linarith)
        nlinarith only [h]

/-- Shrinking and covering cannot produce a shallow new opposite pair
under the depth margin. Deep pairs retain the required height gap. -/
theorem depth_gap_margin (s e a M d₁ d₂ d₁' d₂' gap gap' G : ℝ)
    (hs : 0 < s) (depth_margin : s*a + 2*e < 1)
    (height_margin : M < s*G - 2*e)
    (err₁ : d₁' ≤ s*d₁ + 2*e) (err₂ : d₂' ≤ s*d₂ + 2*e)
    (err_gap : s*gap - 2*e ≤ gap')
    (old_gap : a ≤ d₁ → a ≤ d₂ → G ≤ gap)
    (new₁ : 1 < d₁') (new₂ : 1 < d₂') : M < gap' := by
  have hd₁ : a < d₁ := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [depth_margin, err₁, new₁]
  have hd₂ : a < d₂ := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [depth_margin, err₂, new₂]
  have h := mul_le_mul_of_nonneg_left (old_gap hd₁.le hd₂.le) hs.le
  linarith only [h, height_margin, err_gap]

/-- Comparing the depth with the height at the two signed tilts forces
their sinusoidal coefficients to agree. -/
theorem two_tilt_balance (b H β η c₁ c₂ s₁ s₂ : ℝ)
    (hb : H ≤ b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (positive_tilt : (b-H)*c₁ ≤ (β-η)*s₁)
    (negative_tilt : (b-H)*c₂ ≤ (η-β)*s₂) : b = H ∧ β = η := by
  have d₁ := mul_nonneg (sub_nonneg.mpr hb) hc₁.le
  have d₂ := mul_nonneg (sub_nonneg.mpr hb) hc₂.le
  have h₁ : η ≤ β := by
    by_contra! h
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) hs₁
    linarith only [d₁, positive_tilt, hn]
  have h₂ : β ≤ η := by
    by_contra! h
    have hn := mul_neg_of_neg_of_pos (sub_neg.mpr h) hs₂
    linarith only [d₂, negative_tilt, hn]
  have he := le_antisymm h₂ h₁
  refine ⟨le_antisymm ?_ hb, he⟩
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) hc₁
  rw [he, sub_self, zero_mul] at positive_tilt
  linarith only [hp, positive_tilt]

/-- The second derivative of height minus the two weighted depth derivatives
along the common tangent to the contact constraints. -/
theorem bridge_curvature (c d α β weightX weightZ k M : ℝ)
    (first : weightX*α = c) (second : weightZ*β = d) :
    M-k*(c^2+d^2) - weightX*(-k*c)*(-k*c-α-α*k^2*d^2) -
        weightZ*(-k*d)*(-k*d-β-β*k^2*c^2) - (1+k^2*(c^2+d^2))*(M-weightX-weightZ) =
      weightX+weightZ-2*k*(c^2+d^2)-2*k^3*c^2*d^2+
        k^2*(weightX*d^2+weightZ*c^2-M*(c^2+d^2)) := by
  have left : weightX*(-k*c)*(-k*c-α-α*k^2*d^2) =
      weightX*k^2*c^2+k*c^2+k^3*c^2*d^2 := by
    calc
      _ = weightX*k^2*c^2+(weightX*α)*k*c+(weightX*α)*k^3*c*d^2 := by ring
      _ = _ := by
        rw [first]
        ring
  have right : weightZ*(-k*d)*(-k*d-β-β*k^2*c^2) =
      weightZ*k^2*d^2+k*d^2+k^3*c^2*d^2 := by
    calc
      _ = weightZ*k^2*d^2+(weightZ*β)*k*d+(weightZ*β)*k^3*d*c^2 := by ring
      _ = _ := by
        rw [second]
        ring
  rw [left, right]
  ring

#print axioms active_cover_weight
#print axioms slab_lift
#print axioms depth_gap_margin
#print axioms two_tilt_balance
#print axioms bridge_curvature

end OrourkeSofa
