import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OrourkeSofa.InTurnRoll

/-- The square slice at the first offset beyond the quadrant argument. -/
theorem square_slice_endpoint {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hcd : d ≤ c)
    (hn : c^2+d^2=1) : 1/(2*c) ≤ (1+d)/2 := by
  apply (div_le_iff₀ (by positivity : 0 < 2*c)).2
  have hcs : d^2 ≤ c*d := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hcd)]
  have he : (1+c)*(c*(1+d)-1) = c*d-d^2+c^2*d := by nlinarith only [hn]
  have hprod : 0 ≤ (1+c)*(c*(1+d)-1) := by
    nlinarith only [he, hcs, mul_nonneg (sq_nonneg c) hd]
  have hnonneg : 0 ≤ c*(1+d)-1 :=
    nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hprod) (by positivity)
  nlinarith only [hnonneg]

theorem square_slice_last_offset {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hc₁ : c ≤ 1) (hd₁ : d ≤ 1) : ((c+d)/2-1/2)/(c*d) ≤ 1/2 := by
  apply (div_le_iff₀ (mul_pos hc hd)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr hd₁)]

theorem band_rational_margins :
    (4843/10000 : ℝ)^2 < (10/9)^2-1 ∧
    (568/1000 : ℝ)^2 > (23/20)^2-1 ∧
    (664/1000 : ℝ)^2 > (6/5)^2-1 ∧
    (3/4 : ℝ)^2 = (5/4)^2-1 ∧
    (831/1000 : ℝ)^2 > (13/10)^2-1 ∧
    ((10/9)/(4843/10000)-3*(10/9)+2*(141422/100000 : ℝ))/2 < 1 ∧
    ((23/20)/(568/1000)-3*(23/20)+2*(141421/100000 : ℝ))/2 > 7/10 ∧
    ((6/5)/(664/1000)-3*(6/5)+2*(141421/100000 : ℝ))/2 > 1/2 ∧
    ((5/4)/(3/4)-3*(5/4)+2*(141421/100000 : ℝ))/2 > 37/100 ∧
    ((13/10)/(831/1000)-3*(13/10)+2*(141421/100000 : ℝ))/2 > 6/25 := by
  norm_num

theorem ideal_roll_volume_margin :
    (20/9 : ℝ)*(1/2+Real.pi/8)+2+50/27-Real.sqrt 19/9-20*Real.sqrt 2/9
      -4106293/1080000000 < 441/200 := by
  have h₁ : (435889/100000 : ℝ) < Real.sqrt 19 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h₂ : (141421/100000 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [Real.pi_lt_d4,h₁,h₂]

theorem small_pitch_volume_margin :
    (999999/10^6 : ℝ)^2 < 1-(1/1200)^2 ∧
    (141422/100000 : ℝ)^2 > 2 ∧
    (441/200 : ℝ)*((1+4/1200)/(999999/10^6)+(141422/100000)/50000)^2
       /(999999/10^6) < 111/50 := by
  norm_num

theorem independent_yaws_volume_margin :
    (999997/10^6 : ℝ)^2 < 1-(1/500)^2 ∧
    (441/200 : ℝ)*((1+(23/4)*(1/500))/(999997/10^6)+(141422/100000)/10000)^2
       /(987/1000)^2 < 58/25 := by
  norm_num

end OrourkeSofa.InTurnRoll
