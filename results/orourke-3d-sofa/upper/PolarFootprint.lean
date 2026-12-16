import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OrourkeSofa

private noncomputable def clippedDepth (c x : ℝ) : ℝ := min c (max 0 x)

theorem polar_clipped_corner_loss (a c m b : ℝ)
    (hm : 0 ≤ m) (hma : m ≤ a) (hc : 0 ≤ c)
    (hsaturation : 2*a^2 + 2*m^2 ≤ c^2) (hb : 0 ≤ b) :
    2*a^2 + 2*(min b m)^2 ≤ clippedDepth c (a+b)^2 + clippedDepth c (a-b)^2 := by
  have ha := hm.trans hma
  have hm' := le_min hb hm
  have hb' := min_le_left b m
  have hsqb := (sq_le_sq₀ hm' hb).mpr hb'
  have hsqm := (sq_le_sq₀ hm' hm).mpr (min_le_right b m)
  by_cases htop : a+b ≤ c
  · have hplus : clippedDepth c (a+b) = a+b := by
      simp [clippedDepth, max_eq_right (add_nonneg ha hb), min_eq_right htop]
    rw [hplus]
    by_cases hbot : b ≤ a
    · have hminus : clippedDepth c (a-b) = a-b := by
        simp [clippedDepth, max_eq_right (sub_nonneg.mpr hbot), min_eq_right (by linarith : a-b ≤ c)]
      rw [hminus]
      nlinarith only [hsqb]
    · have hminus : clippedDepth c (a-b) = 0 := by
        simp [clippedDepth, max_eq_left (by linarith : a-b ≤ 0), min_eq_right hc]
      rw [hminus]
      have htwo := (sq_le_sq₀ (by linarith : 0 ≤ 2*a) (add_nonneg ha hb)).mpr (by linarith)
      have hsmall := (sq_le_sq₀ hm ha).mpr hma
      nlinarith only [htwo, hsmall, hsqm]
  · have hplus : clippedDepth c (a+b) = c := by
      simp [clippedDepth, max_eq_right (add_nonneg ha hb), min_eq_left (by linarith : c ≤ a+b)]
    rw [hplus]
    nlinarith only [hsaturation, hsqm, sq_nonneg (clippedDepth c (a-b))]

theorem polar_shift_tradeoff (u l q a b : ℝ)
    (hu : 0 ≤ u) (hq : q ≤ 1) (ha : 0 ≤ a) (hbalance : u*(1-q) = l*q) :
    u*(1-q)*a^2 + l*(b+q*a)^2 ≤ u*(max 0 (a+b))^2 + l*b^2 := by
  have hz : 0 ≤ (1-q)*a := mul_nonneg (by linarith) ha
  have hhinge : 2*((1-q)*a)*(a+b) - ((1-q)*a)^2 ≤ (max 0 (a+b))^2 := by
    by_cases hab : 0 ≤ a+b
    · rw [max_eq_right hab]
      nlinarith only [sq_nonneg (a+b-(1-q)*a)]
    · have hab' : a+b ≤ 0 := by linarith
      rw [max_eq_left hab']
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hz hab', sq_nonneg ((1-q)*a)]
  have hzero : u*(1-q) - l*q = 0 := sub_eq_zero.mpr hbalance
  calc
    _ = u*(2*((1-q)*a)*(a+b) - ((1-q)*a)^2) + l*b^2 := by
      calc
        _ = u*(2*((1-q)*a)*(a+b) - ((1-q)*a)^2) + l*b^2
              - (q*a^2+2*a*b)*(u*(1-q)-l*q) := by ring
        _ = _ := by rw [hzero, mul_zero, sub_zero]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hhinge hu) _

theorem polar_shift_directions (t x z : ℝ) :
    2*t*(x^2+z^2) = t*((x+z)^2 + (z-x)^2) := by ring

theorem polar_strip_sqrt_polynomial (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.sqrt (1-z) ≤ 1-z/2-z^2/8-z^3/16 := by
  apply Real.sqrt_le_iff.mpr
  have h₂ : z^2 ≤ z := by nlinarith only [mul_nonneg hz (sub_nonneg.mpr hz1)]
  have h₃ : z^3 ≤ z^2 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz1)]
  refine ⟨by linarith, ?_⟩
  have heq : (1-z/2-z^2/8-z^3/16)^2 = 1-z+(5/64)*z^4+z^5/64+z^6/256 := by ring
  rw [heq]
  have h₄ : 0 ≤ z^4 := pow_nonneg hz _
  have h₅ : 0 ≤ z^5 := pow_nonneg hz _
  have h₆ : 0 ≤ z^6 := pow_nonneg hz _
  linarith

theorem polar_footprint_constants :
    let r : ℝ := 23/1000
    let k : ℝ := 999735/1000000
    let kap : ℝ := 987/1000
    let bLo : ℝ := 707106781/10^9
    let bHi : ℝ := 707106782/10^9
    let rt : ℝ := 1414213563/10^9
    let u := 1/k
    let a := 567/200+bHi*r/(1+k)
    let b := a+u/2
    let t := 2*(28/25)/kap-u
    let h := 2*rt/kap-u
    let q := u/(u+2*t)
    let m : ℝ := 7/50
    let corners := u*r^2*h*(2*a-h/2)
    let wings := (567/100)^2*r^2*(2161/1000-u)/(2*k)
    let same := 1-bHi-(1+q)*b*r
    let opposite := 1-bHi-2*q*(bHi-1/2)-(1-q)*b*rt*r
    k^2 < 1-r^2 ∧ bLo^2 < 1/2 ∧ 1/2 < bHi^2 ∧ 2 < rt^2 ∧
    0 < t ∧ t < h ∧ u+h < b ∧ h < 2*a ∧ 1/2+b*r < bLo ∧
    m < bLo-1/2-(b-u)*r ∧ bHi-1/2+m < bLo/2 ∧
    2*m^2 < (bLo/2)^2 - 2*(bHi-1/2)^2 ∧ 0 < bLo-1/2-b*r ∧
    0 < same ∧ 0 < opposite ∧ corners < t*same^2 ∧ wings < t*opposite^2 ∧
    corners+wings < 2*t*m^2-u*(1-q)*(bHi-1/2)^2 := by
  norm_num

end OrourkeSofa
