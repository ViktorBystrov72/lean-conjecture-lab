import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OrourkeSofa

theorem extrusion_narrow_constants :
    (3943/1000 : ℝ) < 1877/476 ∧
    (3993/1000 : ℝ) < 3754/931 ∧
    (3993/1000 : ℝ) < 1877/470 ∧
    2*(6839/10000 : ℝ)^2+(1000/3943)^2 < 1 ∧
    2*(6845/10000 : ℝ)^2+(1000/3993)^2 < 1 ∧
    1 < (6839/10000 : ℝ)^2+(73/100)^2 ∧
    1 < (6845/10000 : ℝ)^2+(73/100)^2 ∧
    1 < (3943/2000 : ℝ)*(6839/10000)-(119/250)*(73/100) ∧
    1 < (3993/2000 : ℝ)*(6845/10000)-(1/2)*(73/100) := by
  norm_num

theorem extrusion_slab_constants :
    (357/500 : ℝ)^2 < 1-(7/10)^2 ∧
    (99/500 : ℝ)^2 < 1-(49/50)^2 ∧
    1 < (119/250 : ℝ)*(357/500)+(19/20)*(7/10) ∧
    1 < (119/250 : ℝ)*(99/500)+(19/20)*(49/50) ∧
    1 < (49/100 : ℝ)*(357/500)+(47/50)*(7/10) ∧
    1 < (49/100 : ℝ)*(99/500)+(47/50)*(49/50) ∧
    1 < (1/2 : ℝ)*(357/500)+(23/25)*(7/10) ∧
    1 < (1/2 : ℝ)*(99/500)+(23/25)*(49/50) ∧
    (7/50 : ℝ)^2 < 1-2*(7/10)^2 ∧
    (9/5 : ℝ) < 1877/1000 ∧
    (2829/1000 : ℝ) < 1877/1000+2*(23/25-1/3) ∧
    (2829/1000 : ℝ) < (4/3)*(1877/1000)+2*(23/25-7/10) ∧
    (1-(23/25 : ℝ)/3)^2 < (3/4)^2*(1-(1/3)^2) ∧
    (2 : ℝ) < (2829/2000)^2 := by
  norm_num

private def squaredSlabRatio (a b : ℝ) : ℝ :=
  (1-a)^2*(1-b)^2+a^2+b^2

private theorem slab_ratio_between_endpoints (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 7/10) (h0 : squaredSlabRatio 0 b ≤ 1)
    (h1 : squaredSlabRatio (7/10) b ≤ 1) : squaredSlabRatio a b ≤ 1 := by
  have hw₀ : 0 ≤ (10/7 : ℝ)*a := by positivity
  have hw₁ : 0 ≤ 1-(10/7 : ℝ)*a := by linarith
  have hc : 0 ≤ ((1-b)^2+1)*a*(7/10-a) :=
    mul_nonneg (mul_nonneg (by positivity) ha) (sub_nonneg.mpr ha')
  calc
    squaredSlabRatio a b ≤ (1-(10/7)*a)*squaredSlabRatio 0 b +
        ((10/7)*a)*squaredSlabRatio (7/10) b := by
      unfold squaredSlabRatio
      nlinarith only [hc]
    _ ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left h0 hw₁, mul_le_mul_of_nonneg_left h1 hw₀]

theorem extrusion_low_slab_pair (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 7/10) (hb' : b ≤ 7/10) : (1-a)*(1-b) ≤ Real.sqrt (1-a^2-b^2) := by
  have h0 : squaredSlabRatio 0 b ≤ 1 := by
    rw [show squaredSlabRatio 0 b = squaredSlabRatio b 0 by unfold squaredSlabRatio; ring]
    apply slab_ratio_between_endpoints b 0 hb hb' <;> norm_num [squaredSlabRatio]
  have h1 : squaredSlabRatio (7/10) b ≤ 1 := by
    rw [show squaredSlabRatio (7/10) b = squaredSlabRatio b (7/10) by unfold squaredSlabRatio; ring]
    apply slab_ratio_between_endpoints b (7/10) hb hb' <;> norm_num [squaredSlabRatio]
  have hcap := slab_ratio_between_endpoints a b ha ha' h0 h1
  have hs : ((1-a)*(1-b))^2 ≤ 1-a^2-b^2 := by
    rw [mul_pow]
    unfold squaredSlabRatio at hcap
    linarith
  exact (Real.le_sqrt (mul_nonneg (by linarith) (by linarith)) ((sq_nonneg _).trans hs)).2 hs

theorem extrusion_bridge_constants :
    (25/46 : ℝ) < (141/1000)*(3999/1000-141/1000) ∧
    (7/10 : ℝ)^2 < (1-(141/1000)^2)/2 ∧
    (2492/5000 : ℝ) < (13/100)*(3999/1000-13/100) ∧
    (1934/1000 : ℝ) < (3999/1000-13/100)/2 ∧
    2*(683/1000 : ℝ)^2+(1000/3869)^2 < 1 ∧
    1 < (683/1000 : ℝ)^2+(731/1000)^2 ∧
    (1/2 : ℝ) < (71/100)^2 ∧
    2*(71/100 : ℝ)/(3869/1000) < 3/8 ∧
    2*(7/10 : ℝ)^2+(141/1000)^2 < 1 := by
  norm_num

/-- The same midpoint coordinate controls both components of the displacement. -/
theorem extrusion_bridge_loss (R τ z c : ℝ) (hτ : 0 ≤ τ)
    (hz : z ≤ R-τ) (hR : 2*R ≤ 504/1000)
    (hR' : 2*R ≤ 495/1000+(67/1000)*c) (hτ' : (1934/1000)*c ≤ τ) :
    (R+z)*(731/1000+(3/8)*(R-z)) ≤
      (731/1000)*(495/1000+(67/1000)*c)-(542/1000)*(1934/1000)*c := by
  have hdiff := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ (731/1000 : ℝ)-(3/8)*(R-τ+z) by linarith)
  have htail := mul_nonneg hτ (show 0 ≤ (189/1000 : ℝ)-(3/4)*R by linarith)
  calc
    (R+z)*(731/1000+(3/8)*(R-z)) ≤ (2*R-τ)*(731/1000+(3/8)*τ) := by
      nlinarith only [hdiff]
    _ ≤ (731/1000)*(2*R)-(542/1000)*τ := by
      nlinarith only [htail, sq_nonneg τ]
    _ ≤ (731/1000)*(495/1000+(67/1000)*c)-(542/1000)*(1934/1000)*c := by
      linarith

theorem extrusion_bridge_margin (c : ℝ) (hc : 0 ≤ c) :
    1 < (683/1000 : ℝ)*(3999/2000-c/2) -
      ((731/1000)*(495/1000+(67/1000)*c)-(542/1000)*(1934/1000)*c) := by
  linarith

theorem almost_unit_extrusion_constants :
    2*(684/1000 : ℝ)^2+(44/175)^2 < 1 ∧
    1 < (684/1000 : ℝ)^2+(73/100)^2 ∧
    1 < (175/88 : ℝ)*(684/1000)-(11/25)*(73/100) ∧
    1 < (11/25 : ℝ)*(357/500)+(197/200)*(7/10) ∧
    1 < (11/25 : ℝ)*(99/500)+(197/200)*(49/50) ∧
    (23/20 : ℝ) < 7/4 ∧
    (2829/1000 : ℝ) < 7/4+2*(197/200-1/3) ∧
    (2829/1000 : ℝ) < (25/18)*(7/4)+2*(197/200-7/10) ∧
    (1-(197/200 : ℝ)/3)^2 < (18/25)^2*(1-(1/3)^2) ∧
    (100/197 : ℝ) < (137/1000)*(3877/1000-137/1000) ∧
    (7/10 : ℝ)^2 < (1-(137/1000)^2)/2 ∧
    (4347/10000 : ℝ) < (3/25)*(3877/1000-3/25) ∧
    (939/500 : ℝ) < (3877/1000-3/25)/2 ∧
    2*(1363/2000 : ℝ)^2+(1000/3757)^2 < 1 ∧
    1 < (1363/2000 : ℝ)^2+(733/1000)^2 ∧
    2*(71/100 : ℝ)/(3757/1000) < 19/50 ∧
    2*(7/10 : ℝ)^2+(137/1000)^2 < 1 := by
  norm_num

theorem almost_unit_extrusion_bridge_margin (c : ℝ) (hc : 0 ≤ c) :
    1 < (1363/2000 : ℝ)*(3877/2000-c/2) -
      ((733/1000)*(430/1000+(62/1000)*c)-(566/1000)*(939/500)*c) := by
  linarith

theorem extrusion_distance_constants :
    (3877/1000 : ℝ) < (4-2/80)/(1+2/80) ∧
    (197/200 : ℝ) < 202/205 ∧
    (7/4 : ℝ) < (40/41)^3*(236/125) := by
  norm_num

end OrourkeSofa
