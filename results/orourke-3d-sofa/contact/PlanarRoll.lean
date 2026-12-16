import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

/-- With a fixed mass multiplier, cap the common height at the available
height in each planar fiber. -/
theorem clipped_cubic_minimum (x cap t : ℝ)
    (hx : 0 ≤ x) (hxc : x ≤ cap) (ht : 0 ≤ t) :
    (min t cap)^3 - 3*t^2*min t cap ≤ x^3 - 3*t^2*x := by
  by_cases hc : cap ≤ t
  · rw [min_eq_right hc]
    have hcap : 0 ≤ cap := hx.trans hxc
    have hx' : x ≤ t := hxc.trans hc
    have hxx : x^2 ≤ t^2 := (sq_le_sq₀ hx ht).2 hx'
    have hcc : cap^2 ≤ t^2 := (sq_le_sq₀ hcap ht).2 hc
    have hxc' : x*cap ≤ t*t := mul_le_mul hx' hc hcap ht
    have hsum : x^2+x*cap+cap^2 ≤ 3*t^2 := by
      nlinarith only [hxx, hcc, hxc']
    have hprod := mul_nonneg (sub_nonneg.mpr hxc) (sub_nonneg.mpr hsum)
    nlinarith only [hprod]
  · rw [min_eq_left (not_le.mp hc).le]
    have ht' : 0 ≤ x+2*t := by linarith only [hx, ht]
    have hprod := mul_nonneg (sq_nonneg (x-t)) ht'
    nlinarith only [hprod]

theorem planar_roll_angle_constants :
    (2/5 : ℝ)^2 < 19/100 ∧
    (19/100 : ℝ) < (11/25)^2 ∧
    ((9/10 : ℝ)/(5/8)-1)^2 > 19/100 ∧
    ((9/10 : ℝ)/(627/1000)-1)^2 < 19/100 ∧
    ((9/10 : ℝ)/(11/25))-6/7-627/1000 > 0 ∧
    (4/7 : ℝ) < 5/8 ∧
    (11/14 : ℝ)+627/1000-((5/8)-(5/8)^3/3+(5/8)^5/5-(5/8)^7/7) < 6/7 := by
  norm_num

theorem planar_roll_volume_constants :
    2*(29/12 : ℝ)*(37/60)-2*(37/60)^2 = 111/50 ∧
    (111/50 : ℝ)-(2*(29/12)*(37/60)^3-3*(37/60)^4)/7 = 192331513/90720000 ∧
    (15/8 : ℝ)/(9/10) < 192331513/90720000 ∧
    (192331513/90720000 : ℝ) < 2121/1000 := by
  norm_num

theorem planar_roll_disk_dual_constants :
    (787/1000 : ℝ)^2 < 1-(37/60)^2 ∧
    (213/1000 : ℝ) < (4/5)^2/2 ∧
    (213/1000 : ℝ) < 3*(9/10)^2/7 ∧
    (213/1000 : ℝ)*(4/5)-(4/5)^3/6 = 319/3750 ∧
    (213/1000 : ℝ)*(9/10)-(9/10)^3/7 = 6129/70000 ∧
    (319/3750 : ℝ) < (37/60)^3/3+(37/60)^5/10+3*(37/60)^7/56 ∧
    (6129/70000 : ℝ) < (37/60)^3/3+(37/60)^5/10+3*(37/60)^7/56 := by
  norm_num

theorem planar_roll_disk_polynomials (x : ℝ) :
    (1-x)*(1+x/2+3*x^2/8)^2 = 1-5*x^3/8-15*x^4/64-9*x^5/64 ∧
    (1-x/2-x^2/8-x^3/16)^2-(1-x) = 5*x^4/64+x^5/64+x^6/256 := by
  constructor <;> ring

theorem planar_roll_refined_volume_constants :
    (111/50 : ℝ)
          -(2*(29/12)*(37/60)^3-3*(37/60)^4)/6
          -(2*(29/12)*(37/60)^5-(10/3)*(37/60)^6)/40
          -(2*(29/12)*(37/60)^7-(7/2)*(37/60)^8)/112
      = 8763728112648923/4180377600000000 ∧
    (25/12 : ℝ) < 8763728112648923/4180377600000000 ∧
    (8763728112648923/4180377600000000 : ℝ) < 2097/1000 := by
  norm_num

#print axioms clipped_cubic_minimum
#print axioms planar_roll_angle_constants
#print axioms planar_roll_volume_constants
#print axioms planar_roll_disk_dual_constants
#print axioms planar_roll_disk_polynomials
#print axioms planar_roll_refined_volume_constants

end OrourkeSofa
