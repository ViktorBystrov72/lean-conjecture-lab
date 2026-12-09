import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

/-- The two ratio thresholds used to force positive mass in each wing. -/
theorem bridge_intercept_ratio_constants :
    4*(777/1000 : ℝ)*(1-77/100)^2 > (1-777/1000)^2*(1+77/100)^2 ∧
    4*(19/20 : ℝ)*(1-9/10)^2 > (1-19/20)^2*(1+9/10)^2 := by
  norm_num

theorem bridge_intercept_length_constants :
    ((3999/1000 : ℝ)^2-2)/((3999/1000)^2+2) > 777/1000 ∧
    (3999/1000 : ℝ)/(1+1000/777) > 349/200 ∧
    (20/19 : ℝ)^2-1 > (8/25)^2 ∧
    (20/19 : ℝ)^2-1 < (1/3)^2 := by
  norm_num

theorem bridge_intercept_slab_margins :
    (1001/10000 : ℝ)^2 < (101/1000)^2*(1-(1001/10000)^2) ∧
    (1+(1001/10000 : ℝ)^2)/(1-(1001/10000)^2) < 511/500 ∧
    (511/500 : ℝ) < (1011/1000)^2 := by
  norm_num

/-- The middle part of the two-uniform density gives a moment no larger
than the coordinate-direction moment at the same norm. -/
theorem square_moment_flat_sign (a b t : ℝ) (ha : 7/10 ≤ a)
    (hcircle : a^2+b^2=1) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hsmall : t ≤ 1/5) (hflat : 2*t ≤ a-b) :
    1-2*a+12*t^2 ≤ 0 := by
  by_cases h : 3/4 ≤ a
  · have hs : t^2 ≤ (1/5 : ℝ)^2 := (sq_le_sq₀ ht (by norm_num)).2 hsmall
    linarith
  · have hb' : 33/50 ≤ b := by
      by_contra! hbad
      have ha' : a^2 ≤ (3/4 : ℝ)^2 := (sq_le_sq₀ (by linarith) (by norm_num)).2
        (lt_of_not_ge h).le
      have hb'' : b^2 ≤ (33/50 : ℝ)^2 := (sq_le_sq₀ hb (by norm_num)).2 hbad.le
      linarith
    have hsmall' : t ≤ 9/200 := by linarith
    have hs : t^2 ≤ (9/200 : ℝ)^2 := (sq_le_sq₀ ht (by norm_num)).2 hsmall'
    linarith

/-- At the diagonal angular endpoint the corner moment comparison is
positive throughout the central range. -/
theorem square_moment_diagonal_arithmetic :
    0 < 3-2*(17/12 : ℝ)+3*(1-17/12)*(2/5)^2+(2/5)^3 := by
  norm_num

/-- The absolute-moment headroom bound at the smaller bridge inclinations. -/
theorem bridge_intercept_low (s D : ℝ) (hs : 8/25 ≤ s)
    (hD : 3999/1000+16/125-(125/256)*(511/500)
          +(349/200-125/256)*s^2-(125/256)*(101/500)*s ≤ D) :
    371/100 < D := by
  have hprod := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ (349/200-125/256 : ℝ)*(s+8/25)-(125/256)*(101/500) by linarith)
  nlinarith only [hD, hprod]

/-- The sharper central moment bound at the greater bridge inclinations. -/
theorem bridge_intercept_high (s D : ℝ)
    (hD : 3999/1000-1011/1000+732/1000+(6/5)*s^2-(101/1000)*s ≤ D) :
    371/100 < D := by
  nlinarith only [hD, sq_nonneg (s-101/2400)]

#print axioms bridge_intercept_low
#print axioms bridge_intercept_high

/-- The constants of the anchored small-tilt estimate and the second
headroom comparison. -/
theorem anchored_bridge_constants :
    (9975/10000 : ℝ)^2+(7/100)^2 < 1 ∧
    (1+4001/10000 : ℝ)^2
      < (131/100)^2*(1-(1001/10000)^2)*(1+(4001/10000)^2) ∧
    (1859/500 : ℝ)+131/100 < 507/100 ∧
    (507/100 : ℝ) < 3999/1000+27/25 ∧
    (50/47 : ℝ)^2-1 > (9/25)^2 ∧
    (50/47 : ℝ)^2-1 < (3/8)^2 ∧
    4*(47/50 : ℝ)*(1-93/100)^2 > (1-47/50)^2*(1+93/100)^2 ∧
    4*(2*(657/10000 : ℝ))*(51/50) > (732/1000)^2 := by
  norm_num

theorem anchored_bridge_norm (s : ℝ) (hs : 7/100 ≤ s) :
    (51/50 : ℝ)^2 < 511/500+(101/500)*s+s^2 := by
  have sq : (7/100 : ℝ)^2 ≤ s^2 := (sq_le_sq₀ (by norm_num) (by linarith)).2 hs
  linarith

theorem anchored_intercept_low (s D : ℝ) (hs : 9/25 ≤ s)
    (hD : 3999/1000+2*(311/5000)-(511/500)/(32*(311/5000))
          +(349/200-1/(32*(311/5000)))*s^2-(101/500)/(32*(311/5000))*s ≤ D) :
    1859/500 < D := by
  have hprod := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ (349/200-1/(32*(311/5000)) : ℝ)*(s+9/25)-
      (101/500)/(32*(311/5000)) by
        norm_num at hs ⊢
        linarith)
  nlinarith only [hD, hprod]

theorem anchored_intercept_high (s D : ℝ) (hs : 7/100 ≤ s)
    (hD : 3999/1000-1011/1000+732/1000+(6/5)*s^2-(101/1000)*s ≤ D) :
    1859/500 < D := by
  have hprod := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ (6/5 : ℝ)*(s+7/100)-101/1000 by linarith)
  nlinarith only [hD, hprod]

#print axioms anchored_intercept_low
#print axioms anchored_intercept_high

end OrourkeSofa
