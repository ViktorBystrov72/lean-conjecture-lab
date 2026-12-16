import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

/-- Either end of a translated height band has a convex fiber cap. -/
theorem end_hinge_convex (a b t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 ((1-t)*a + t*b) ≤ (1-t)*max 0 a + t*max 0 b := by
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht1
  apply max_le
  · exact add_nonneg (mul_nonneg h₀ (le_max_left _ _))
      (mul_nonneg ht (le_max_left _ _))
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h₀)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

/-- An evaluated opposite-end constraint removes the individual window centre. -/
theorem lower_envelope_at_anchor (one five G L R left right anchor receiver : ℝ)
    (h : G ≤ R + right*anchor - five) :
    one - (L+left*receiver) + G ≤ R-L-(five-one)+right*anchor-left*receiver := by
  linarith only [h]

theorem end_average_retains_trial (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    31/1000 < (7/25-3*t/100)^2/(2*(5/4-9*t/20)) := by
  have hden : 0 < 2*(5/4-9*t/20) := by linarith
  apply (lt_div_iff₀ hden).mpr
  nlinarith only [ht, sq_nonneg t]

theorem joint_end_example_constants :
    (129/40 : ℝ)-4+(5/4+4/5)/2 = 1/4 ∧
    (651/200 : ℝ)-4+(5/4+4/5)/2 = 7/25 ∧
    (7/25-1/4 : ℝ)/(5/4-4/5) = 1/15 ∧
    (7/25 : ℝ)^2/(2*(5/4)) - (7/25-1/4)*(1/15)/2 = 759/25000 ∧
    (2266981/1000000 : ℝ)+759/25000 < 2298/1000 := by norm_num

/-- On the tested inclination band the transverse radius is two-Lipschitz
as a function of reciprocal inclination. -/
theorem end_radius_delta (t₀ t₁ r₀ r₁ : ℝ)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (hr₀ : t₀/2 ≤ r₀) (hr₁ : t₁/2 ≤ r₁)
    (hs₀ : r₀^2 = t₀^2-1) (hs₁ : r₁^2 = t₁^2-1) :
    r₁-r₀ ≤ 2*(t₁-t₀) := by
  have hsum : 0 < r₁+r₀ := by linarith
  have hsum' : t₁+t₀ ≤ 2*(r₁+r₀) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum' (sub_nonneg.mpr ht)
  have he : (r₁-r₀)*(r₁+r₀) = (t₁-t₀)*(t₁+t₀) := by nlinarith only [hs₀, hs₁]
  apply (mul_le_mul_iff_right₀ hsum).mp
  nlinarith only [he, hmul]

theorem reciprocal_end_row_decreases (base a t₀ t₁ r₀ r₁ c : ℝ)
    (ht : t₀ ≤ t₁) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (hradius : r₁-r₀ ≤ 2*(t₁-t₀)) :
    base-4*t₁-a+r₁*c ≤ base-4*t₀-a+r₀*c := by
  have h1 := mul_le_mul_of_nonneg_right hradius hc
  have h2 := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr ht)
  nlinarith only [h1, h2]

theorem low_inclination_end_margins :
    (173/200 : ℝ)^2 < 3/4 ∧ (40/37 : ℝ)^2 < 3 ∧
    1/(43/50 : ℝ)^2 - 1 < (37/40)^2 ∧
    (2129999/1000000 : ℝ)+166539/1000000 < 23/10 := by norm_num

/-- Opposite transverse terms cancel on the same actual anchor displacement. -/
theorem opposite_anchor_rows_infeasible (c r a u du dv : ℝ)
    (hr : 0 ≤ r) (hv : dv ≤ -u) (hc : 1 < c+r*u)
    (h₁ : c-r*dv+a*du ≤ 1) (h₂ : c-r*dv-a*du ≤ 1) : False := by
  have hrow := mul_le_mul_of_nonneg_left hv hr
  linarith only [hrow, hc, h₁, h₂]

theorem shared_anchor_example_margins :
    let k : ℝ := 56/65
    let r : ℝ := 33/65
    let p : ℝ := 1500/15661
    let c : ℝ := 15589/15661
    let a : ℝ := 48/73
    let b : ℝ := 55/73
    let lo := 4*r-(1414214/1000000)*k
    let hi := 4*r-(1414213/1000000)*k
    let rate := c*b-p*r/k
    k^2+r^2 = 1 ∧ p^2+c^2 = 1 ∧ a^2+b^2 = 1 ∧
    (1414213/1000000 : ℝ)^2 < 2 ∧ 2 < (1414214/1000000 : ℝ)^2 ∧
    0 < lo ∧ lo < hi ∧ hi < 1 ∧ 0 < (1-hi)/k ∧ (1-lo)/k < 1 ∧
    0 < rate ∧ 126/125 < 4*p/k+rate*lo ∧
    995/1000 < p*(4-r)/k+c*b-c*a*(1-lo)/k ∧
    p*(4-r)/k+c*b-c*a*(1-hi)/k < 996/1000 ∧
    503/500 < 4*p/k+rate*(lo-(1414214/1000000)*k/1000)-1/1000 := by
  norm_num

theorem anchor_pitch_range_constants :
    (5017/10000 : ℝ)^2 < 1-(173/200)^2 ∧ 1-(43/50 : ℝ)^2 < (511/1000)^2 ∧
    (783/1000 : ℝ) < 4*(5017/10000)-(1414214/1000000)*(173/200) ∧
    4*(511/1000)-(1414213/1000000)*(43/50 : ℝ) < 1 ∧
    1/(43/50 : ℝ)^2 - 1 < (3/5)^2 ∧
    (4149/1000 : ℝ) < 4*(43/50)+(1414213/1000000)*(5017/10000) ∧
    (987/1000 : ℝ)^2 < 1-(4/25)^2 ∧ (998/1000 : ℝ)^2 < 1-(53/1000)^2 ∧
    (4/25 : ℝ)*(3/5) < (987/1000)*(73/100) ∧
    1 < (53/500 : ℝ)*(4149/1000)+(987/1000)*(73/100)*(783/1000) ∧
    1 < (53/1000 : ℝ)*(4149/1000)+(998/1000)*(783/1000) := by norm_num

theorem anchor_clamp_margins :
    (374/100 : ℝ)^2 < 14 ∧ (1415/1000 : ℝ) - (374/100)/9 < 1 ∧
    (98/100 : ℝ)^2 < 1-(1/6)^2 ∧ (1/3 : ℝ)/(2*(98/100)) < 1/5 ∧
    (1-98/100 : ℝ)*(1415/1000) < 1 := by norm_num

private theorem unit_coordinate_lower (a x : ℝ) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    -|a| ≤ a*x := by
  by_cases ha : 0 ≤ a
  · simpa [abs_of_nonneg ha] using mul_le_mul_of_nonneg_left hx₀ ha
  · have hn : a ≤ 0 := le_of_not_ge ha
    simpa [abs_of_nonpos hn] using mul_le_mul_of_nonpos_left hx₁ hn

/-- A linear inequality on the three-point displacement box is contradicted
by a right side below this explicit minimum. -/
theorem clear_corner_box_minimum (c a₁ a₂ b₁ b₂ h u₁ u₂ v₁ v₂ : ℝ)
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ 4)
    (hu₁ : -1 ≤ u₁) (hu₁' : u₁ ≤ 1) (hu₂ : -1 ≤ u₂) (hu₂' : u₂ ≤ 1)
    (hv₁ : -1 ≤ v₁) (hv₁' : v₁ ≤ 1) (hv₂ : -1 ≤ v₂) (hv₂' : v₂ ≤ 1) :
    min 0 (4*c) - (|a₁|+|a₂|+|b₁|+|b₂|) ≤ c*h+a₁*u₁+a₂*u₂+b₁*v₁+b₂*v₂ := by
  have hc : min 0 (4*c) ≤ c*h := by
    by_cases hc₀ : 0 ≤ c
    · exact (min_le_left _ _).trans (mul_nonneg hc₀ hh₀)
    · have hc₁ : c ≤ 0 := le_of_not_ge hc₀
      calc
        min 0 (4*c) ≤ 4*c := min_le_right _ _
        _ = c*4 := mul_comm _ _
        _ ≤ c*h := mul_le_mul_of_nonpos_left hh₁ hc₁
  linarith only [hc, unit_coordinate_lower a₁ u₁ hu₁ hu₁', unit_coordinate_lower a₂ u₂ hu₂ hu₂',
    unit_coordinate_lower b₁ v₁ hv₁ hv₁', unit_coordinate_lower b₂ v₂ hv₂ hv₂']

/-- The balanced mixed-sign tilt can carry the wing pair only above this
inclination threshold. -/
theorem mixed_wing_tilt_threshold (M k r : ℝ) (hM : 0 ≤ M) (hk : 0 < k)
    (hr : 0 ≤ r) (hunit : r^2 = 1-k^2) (h : M*r < 1+k) :
    (M^2-1)/(M^2+1) < k := by
  have hk1 : 0 < 1+k := by linarith
  have hsum : 0 < (1+k)+M*r := add_pos_of_pos_of_nonneg hk1 (mul_nonneg hM hr)
  have positive := mul_pos (sub_pos.mpr h) hsum
  have identity : ((M^2+1)*k-(M^2-1))*(1+k) = (1+k-M*r)*(1+k+M*r) := by
    calc
      _ = (1+k)^2-M^2*(1-k^2) := by ring
      _ = _ := by rw [← hunit]; ring
  have hpositive : 0 < ((M^2+1)*k-(M^2-1))*(1+k) := by
    rw [identity]
    exact positive
  have hcoeff : 0 < (M^2+1)*k-(M^2-1) := (mul_pos_iff_of_pos_right hk1).mp hpositive
  apply (div_lt_iff₀ (by positivity : 0 < M^2+1)).mpr
  nlinarith only [hcoeff]

theorem wing_projection_example_gap :
    let k : ℝ := 15/17
    let x : ℝ := -960/4097
    let z : ℝ := 1672/4097
    let a := 1+x^2/(k*(1+k))
    let b := x*z/(k*(1+k))
    k^2+x^2+z^2 = 1 ∧
    (4/5)*(a-b)-(3/5)*(a+b) > 0 ∧ (4/5)*(a+b)-(3/5)*(a-b) > 0 ∧
    (1414214/1000000 : ℝ)*(5/7)*a+18/1000 < -4*x/k := by norm_num

theorem mixed_anchor_direction_margins :
    (22/25 : ℝ) < ((3999/1000)^2-1)/((3999/1000)^2+1) ∧
    1-(22/25 : ℝ)^2 = 141/625 ∧ 2*(1/3 : ℝ)^2 < 141/625 ∧
    (459/1000 : ℝ)^2 < 141/625-(3/25)^2 ∧
    (3999/1000+25/141 : ℝ)*(579/1000) > 1+1414214/1000000 ∧
    (3/47 : ℝ) = (2-82/47)/4 ∧ 3 < (82/47 : ℝ)^2 := by norm_num

/-- A negative combination of the six right sides rules out the common
corner and two-anchor displacement without any placement variables. -/
theorem six_corner_rows_infeasible
    (t u₁ u₂ v₁ v₂ x₁ x₂ b₁ b₂ l₁ l₂ r₁ r₂ p a b q s w₁ w₂ w₄ w₅ w₆ : ℝ)
    (hn₁ : 0 ≤ w₁) (hn₂ : 0 ≤ w₂) (hn₄ : 0 ≤ w₄) (hn₅ : 0 ≤ w₅) (hn₆ : 0 ≤ w₆)
    (ht : -p+w₅-w₆ = 0)
    (hu₁ : w₂*x₁+w₄*b₁-w₅*l₁ = 0) (hu₂ : w₂*x₂+w₄*b₂-w₅*l₂ = 0)
    (hv₁ : -w₁+w₂*x₁+(1+w₄)*b₁-w₆*r₁ = 0)
    (hv₂ : w₂*x₂+(1+w₄)*b₂-w₆*r₂ = 0)
    (h₁ : -v₁ ≤ 1) (h₂ : x₁*(u₁+v₁)+x₂*(u₂+v₂) ≤ q)
    (h₃ : -p*t+b₁*v₁+b₂*v₂ ≤ s) (h₄ : b₁*(u₁+v₁)+b₂*(u₂+v₂) ≤ s)
    (h₅ : t-l₁*u₁-l₂*u₂ ≤ a) (h₆ : -t-r₁*v₁-r₂*v₂ ≤ b)
    (hneg : w₁+w₂*q+s+w₄*s+w₅*a+w₆*b < 0) : False := by
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ hn₁) (mul_le_mul_of_nonneg_left h₂ hn₂)) h₃)
    (mul_le_mul_of_nonneg_left h₄ hn₄)) (mul_le_mul_of_nonneg_left h₅ hn₅))
    (mul_le_mul_of_nonneg_left h₆ hn₆)
  have hc :
      w₁*(-v₁)+w₂*(x₁*(u₁+v₁)+x₂*(u₂+v₂))+(-p*t+b₁*v₁+b₂*v₂)
        +w₄*(b₁*(u₁+v₁)+b₂*(u₂+v₂))+w₅*(t-l₁*u₁-l₂*u₂)+w₆*(-t-r₁*v₁-r₂*v₂)
      = (-p+w₅-w₆)*t + (w₂*x₁+w₄*b₁-w₅*l₁)*u₁ + (w₂*x₂+w₄*b₂-w₅*l₂)*u₂
        + (-w₁+w₂*x₁+(1+w₄)*b₁-w₆*r₁)*v₁ + (w₂*x₂+(1+w₄)*b₂-w₆*r₂)*v₂ := by ring
  rw [hc, ht, hu₁, hu₂, hv₁, hv₂] at h
  have hnonneg : 0 ≤ w₁+w₂*q+s+w₄*s+w₅*a+w₆*b := by simpa using h
  exact not_lt_of_ge hnonneg hneg

theorem corner_weight_cancellation (x₁ x₂ b₁ b₂ l₁ l₂ r₁ r₂ p gamma m n : ℝ)
    (h₁ : m*x₁+n*b₁ = l₁) (h₂ : m*x₂+n*b₂ = l₂)
    (hy : gamma*(l₂-r₂)+b₂+p*r₂ = 0) :
    let w₁ := gamma*(l₁-r₁)+b₁+p*r₁
    let w₂ := gamma*m
    let w₄ := gamma*n
    let w₅ := gamma
    let w₆ := gamma-p
    (-p+w₅-w₆ = 0) ∧
    w₂*x₁+w₄*b₁-w₅*l₁ = 0 ∧ w₂*x₂+w₄*b₂-w₅*l₂ = 0 ∧
    (-w₁+w₂*x₁+(1+w₄)*b₁-w₆*r₁ = 0) ∧ w₂*x₂+(1+w₄)*b₂-w₆*r₂ = 0 := by
  have hl := congrArg (fun x => gamma*x) h₁
  have hr := congrArg (fun x => gamma*x) h₂
  dsimp at hl hr ⊢
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> nlinarith only [hl, hr, hy]

end OrourkeSofa
