import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

private theorem sqrt_product_lower (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) :
    a + b - c ≤ Real.sqrt a * Real.sqrt b := by
  have hr := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  by_cases h : a + b ≤ c
  · linarith
  have hx : 0 ≤ a + b - c := by linarith
  have hs : (a + b - c) ^ 2 ≤ a * b := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hx ha
  have hsq : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (by linarith : 0 < a + b - c + Real.sqrt a * Real.sqrt b)
  nlinarith only [hp, hs, hsq]

theorem bridge_scaled_root_product (a b u v r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ u) (hbv : b ≤ v) (hu : 0 < u) (hv : 0 < v)
    (hr : 0 ≤ r) (hrsq : r^2 ≤ u*v) :
    r * (a/u + b/v - 1) ≤ Real.sqrt a * Real.sqrt b := by
  have hroot := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  let z := a/u + b/v - 1
  change r*z ≤ Real.sqrt a * Real.sqrt b
  by_cases hz : z ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hr hz).trans hroot
  have hz0 : 0 ≤ z := (lt_of_not_ge hz).le
  have hu1 : a/u ≤ 1 := (div_le_one hu).mpr hau
  have hv1 : b/v ≤ 1 := (div_le_one hv).mpr hbv
  have hzsq : z^2 ≤ a/u * (b/v) := by
    rw [pow_two]
    dsimp [z] at hz0 ⊢
    exact mul_le_mul (by linarith) (by linarith) hz0 (div_nonneg ha hu.le)
  have he : u*v*(a/u * (b/v)) = a*b := by field_simp
  have hrzsq : (r*z)^2 ≤ a*b := by
    calc
      (r*z)^2 = r^2*z^2 := by ring
      _ ≤ u*v*z^2 := mul_le_mul_of_nonneg_right hrsq (sq_nonneg z)
      _ ≤ u*v*(a/u * (b/v)) := mul_le_mul_of_nonneg_left hzsq (mul_nonneg hu.le hv.le)
      _ = a*b := he
  have hr2 : (Real.sqrt a * Real.sqrt b)^2 = a*b := by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (by linarith : 0 < r*z + Real.sqrt a * Real.sqrt b)
  nlinarith only [hp, hrzsq, hr2]

/-- Two linear consequences of removing a planar Minkowski average from a slice. -/
theorem bridge_three_section_bounds (a b d c target t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : d + ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 ≤ target) :
    d + (1 - t) ^ 2 * a + t ^ 2 * b ≤ target ∧
    d + (1 - t ^ 2) * a + (1 - (1 - t) ^ 2) * b ≤ target + 2 * t * (1 - t) * c := by
  have hcoef : 0 ≤ 2 * t * (1 - t) :=
    mul_nonneg (mul_nonneg (by norm_num) ht) (sub_nonneg.mpr ht1)
  have hroot := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have hprod := sqrt_product_lower a b c ha hb hac hbc
  have h0 := mul_nonneg hcoef hroot
  have h1 := mul_le_mul_of_nonneg_left hprod hcoef
  have he : ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 =
      (1 - t) ^ 2 * a + t ^ 2 * b + 2 * t * (1 - t) * (Real.sqrt a * Real.sqrt b) := by
    calc
      _ = (1 - t) ^ 2 * (Real.sqrt a) ^ 2 + t ^ 2 * (Real.sqrt b) ^ 2 +
          2 * t * (1 - t) * (Real.sqrt a * Real.sqrt b) := by ring
      _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [he] at h
  constructor
  · linarith only [h, h0]
  · linarith only [h, h1]

theorem bridge_thickened_capacity (e f c : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hfc : f ≤ c) (hc : c ≤ 1) :
    c^2 - ((1-e)*f+e*c)^2 ≤ 1 - ((1-e)*f+e)^2 - (1-e)*(1-c^2) := by
  apply sub_nonneg.mp
  calc
    _ = e*(1-e)*(1-c)*(1+c-2*f) := by ring
    _ ≥ 0 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg he (by linarith)) (by linarith)) (by linarith)

/-- Bounds for the two sections of the convex lower envelope on the unit square. -/
theorem bridge_thickened_layer_rows (a b j c u v e : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (h : j+(u*Real.sqrt a+v*Real.sqrt b+e)^2 ≤ (1-e)*c+e) :
    j+(u^2+2*e*u)*a+(v^2+2*e*v)*b ≤ (1-e)*c+e*(1-e) ∧
    j+(u^2+2*e*u+2*u*v)*a+(v^2+2*e*v+2*u*v)*b ≤
      (1-e)*c+e*(1-e)+2*u*v := by
  have has := (sq_le_sq₀ ha (Real.sqrt_nonneg a)).mp (by
    rw [Real.sq_sqrt ha]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha1)])
  have hbs := (sq_le_sq₀ hb (Real.sqrt_nonneg b)).mp (by
    rw [Real.sq_sqrt hb]
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb1)])
  have hap := mul_le_mul_of_nonneg_left has (show 0 ≤ 2*e*u by positivity)
  have hbp := mul_le_mul_of_nonneg_left hbs (show 0 ≤ 2*e*v by positivity)
  have hp := mul_le_mul_of_nonneg_left (sqrt_product_lower a b 1 ha hb ha1 hb1)
    (show 0 ≤ 2*u*v by positivity)
  have hp0 : 0 ≤ (2*u*v)*(Real.sqrt a*Real.sqrt b) := by positivity
  have eq : (u*Real.sqrt a+v*Real.sqrt b+e)^2 =
      u^2*a+v^2*b+e^2+(2*e*u)*Real.sqrt a+(2*e*v)*Real.sqrt b+
        (2*u*v)*(Real.sqrt a*Real.sqrt b) := by
    calc
      _ = u^2*(Real.sqrt a)^2+v^2*(Real.sqrt b)^2+e^2+(2*e*u)*Real.sqrt a+
          (2*e*v)*Real.sqrt b+(2*u*v)*(Real.sqrt a*Real.sqrt b) := by ring
      _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [eq] at h
  exact ⟨by nlinarith only [h, hap, hbp, hp0], by nlinarith only [h, hap, hbp, hp]⟩

theorem bridge_paired_section_squares (x y q : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hq : 1/2 ≤ q)
    (hs : x+y ≤ 2*q) : x^2+y^2 ≤ 1+(2*q-1)^2 := by
  by_cases hlow : x+y ≤ 1
  · have hs2 := (sq_le_sq₀ (add_nonneg hx hy) (by norm_num : (0 : ℝ) ≤ 1)).mpr hlow
    nlinarith only [mul_nonneg hx hy, hs2, sq_nonneg (2*q-1)]
  · have hq' : 0 ≤ 2*q-1 := by linarith only [hq]
    have hs2 := (sq_le_sq₀ (by linarith : 0 ≤ x+y-1) hq').mpr
      (by linarith : x+y-1 ≤ 2*q-1)
    nlinarith only [hs2, mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]

theorem bridge_paired_section_deficit (q : ℝ) (hql : 189/211 ≤ q) (hqu : q ≤ 1) :
    1+(2*q-1)^2 ≤ 2-(189/100)*(1-q^2) := by
  have h := mul_nonneg (sub_nonneg.mpr hqu) (by linarith : 0 ≤ (211/100)*q-189/100)
  nlinarith only [h]

theorem bridge_thickened_height_margins :
    (189/211 : ℝ)^2 < 1-(1509/10000)/(4/5) ∧
    (7/100 : ℝ) < (43/50)*(23/10-1109/500) ∧
    (2/25 : ℝ) < (99/100)*(23/10-1109/500) ∧
    (47/1000 : ℝ) < (43/50)*(23/10-449/200) := by
  norm_num

theorem bridge_rolled_square_ratio (c s : ℝ) (hn : c^2+s^2 = 1) (hc : 0 ≤ c)
    (hs : 0 ≤ s) : (c+s-1)^2 = (2*c*s)*((c+s-1)/(c+s+1)) := by
  have hp : 0 < c+s+1 := by linarith
  have he : (c+s-1)*(c+s+1) = 2*c*s := by nlinarith only [hn]
  calc
    _ = (c+s-1)*((c+s-1)*(c+s+1))/(c+s+1) := by
      field_simp [hp.ne']
    _ = _ := by rw [he]; ring

theorem bridge_balanced_roll_arc_margins :
    let d : ℝ := (4/25)*(511/1000)/(1+43/50-(4/25)^2)
    (511/1000 : ℝ)^2 > 1-(43/50)^2 ∧
    d/50 < 1 ∧ (d+1/50)/(1-d/50) < 13/187 ∧
    (1109/500 : ℝ)+(669/250)/(100*(43/50)) < 9/4 ∧
    (43/1000 : ℝ) < (43/50)*(23/10-1109/500)-(669/250)/100 := by
  norm_num

theorem bridge_section_cut_identity (t x y l r : ℝ)
    (hl : l = 0 ∨ l = 1) (hr : r = 0 ∨ r = 1) :
    -(t+x*l-y*r)^2 =
      -t^2+(-2*t*x-x^2+x*y)*l+(2*t*y-y^2+x*y)*r-x*y*|l-r| := by
  rcases hl with h | h <;> rcases hr with g | g <;> rw [h,g] <;> norm_num <;> ring

theorem bridge_nonlinear_height_margins :
    (11/100 : ℝ) < (99/100)*(23/10-547/250) ∧
    (1/10 : ℝ) < (99/100)*(23/10-2197/1000) ∧
    (1/10 : ℝ) < (37/40)*(23/10-547/250) ∧
    (7/100 : ℝ) < (43/50)*(23/10-277/125) := by
  norm_num

theorem bridge_ellipsoid_station_ball_identity (a r z w x : ℝ)
    (ha : a ≠ 0) (hr : r ≠ 0) (hd : a^2-r^2 ≠ 0) :
    (z+x)^2/a^2+(w^2-x^2)/r^2 =
      w^2/r^2+z^2/(a^2-r^2)-(a^2-r^2)/(a^2*r^2)*(x-z*r^2/(a^2-r^2))^2 := by
  field_simp [ha,hr,hd]
  ring

theorem bridge_ellipsoid_station_sample :
    (17/50 : ℝ)^2/(1/2)^2+(4*(1/2-2/5))^2/((3/4)^2-(1/2)^2) < 1 := by
  norm_num

theorem separated_strip_short_gap_constants :
    (299/100 : ℝ)^2+(1-2*(3/8))^2>9 ∧
    (4/5 : ℝ)-(1-3/8)=7/40 := by
  norm_num

theorem separated_midpoint_deficit_constants :
    (1414/1000 : ℝ)^2 < 2 ∧ 2 < (2829/2000 : ℝ)^2 ∧
    2*(829/1000 : ℝ)-2*(4/5)+(22/7)/64 < (1-16/25)^2*(828/1000) ∧
    (339/1000 : ℝ)<(16/25)^2*(828/1000) := by
  norm_num

theorem midpoint_deficit_linear_bound (target source C S h d : ℝ)
    (hh : 0 < h) (hd : 0 < d) (ht : target ≤ C) (hs : source ≤ S)
    (choice : target ≤ C-h ∨ source ≤ S-d) :
    target+(h/d)*source ≤ C+(h/d)*S-h := by
  have hp : 0 ≤ h/d := div_nonneg hh.le hd.le
  rcases choice with ht' | hs'
  · have hs'' := mul_le_mul_of_nonneg_left hs hp
    linarith only [ht',hs'']
  · have hs'' := mul_le_mul_of_nonneg_left hs' hp
    have hid : (h/d)*(S-d)=(h/d)*S-h := by
      rw [mul_sub, div_mul_cancel₀ _ hd.ne']
    rw [hid] at hs''
    linarith only [ht,hs'']

/-- The eight paired inequalities for the sixteen translated height layers. -/
theorem bridge_layer_sum (b0 b1 b2 b3 b4 b5 b6 b7 c c3 c4 c5 c6 c7 : ℝ)
    (h3 : b3 ≤ c3) (h4 : b4 ≤ c4)
    (h05 : 64/169 * b0 + 25/169 * b2 + b5 ≤ c5)
    (h16 : 89/169 * b1 + b6 ≤ c6)
    (h05' : 144/169 * b0 + 105/169 * b2 + b5 ≤ c5 + 160/169 * c)
    (h06 : 3/4 * b0 + 3/4 * b3 + b6 ≤ c6 + c)
    (h16' : 249/169 * b1 + b6 ≤ c6 + 160/169 * c)
    (h17 : 3/4 * b1 + 3/4 * b2 + b7 ≤ c7 + c) :
    b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 ≤
      25/52 * c3 + c4 + c5 + c6 + c7 + 17439/8788 * c := by
  linarith only [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 25/52), h4,
    mul_le_mul_of_nonneg_left h05 (by norm_num : (0 : ℝ) ≤ 251/320),
    mul_le_mul_of_nonneg_left h16 (by norm_num : (0 : ℝ) ≤ 1787/8320),
    mul_le_mul_of_nonneg_left h05' (by norm_num : (0 : ℝ) ≤ 69/320),
    mul_le_mul_of_nonneg_left h06 (by norm_num : (0 : ℝ) ≤ 9/13),
    mul_le_mul_of_nonneg_left h16' (by norm_num : (0 : ℝ) ≤ 773/8320), h17]

theorem bridge_uniform_layer_coefficient (c : ℝ) :
    25/52 * (2*c) + 4 * (2*c) + 17439/8788 * c = 96193/8788 * c := by ring

theorem bridge_layer_chord_margins (s : ℝ) (hs : 1/4 < s) :
    1 < (1/4 : ℝ) * (12*s + 1) ∧ 1 < (40/169 : ℝ) * (13*s + 1) := by
  constructor <;> linarith

/-- Tilting toward a world coordinate axis minimizes the sum of the four
triangle cuts from the centered square at a polar bisector. -/
theorem bridge_polar_corner_loss (k h x : ℝ) (hk : 17/20 ≤ k) (hk1 : k ≤ 1)
    (hh : h = (1 + k - Real.sqrt 2) / 2)
    (hp : 0 < k + (1 + k) * x + 2 * x ^ 2)
    (hm : 0 < k - (1 + k) * x + 2 * x ^ 2) :
    2 * h ^ 2 / k ≤ (h + x) ^ 2 / (k + (1 + k) * x + 2 * x ^ 2) +
      (h - x) ^ 2 / (k - (1 + k) * x + 2 * x ^ 2) := by
  have hkpos : 0 < k := by linarith
  have hq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hqlo : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hqhi : Real.sqrt 2 ≤ (3/2 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hh0 : 0 ≤ h := by linarith
  have hh1 : h ≤ (1 - Real.sqrt 2 / 2) * k := by
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hqlo) (sub_nonneg.mpr hk1)]
  have hmul := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ (2 : ℝ) + Real.sqrt 2)
  have hid : (2 + Real.sqrt 2) * ((1 - Real.sqrt 2 / 2) * k) = k := by
    calc
      _ = (2 - (Real.sqrt 2) ^ 2 / 2) * k := by ring
      _ = _ := by rw [hq]; ring
  rw [hid] at hmul
  have hA : Real.sqrt 2 * h ≤ k - (1 + k) * h := by
    nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr hk1) hh0]
  have hA0 := mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) hh0
  have hA2 := mul_le_mul hA hA hA0 (hA0.trans hA)
  have he : (Real.sqrt 2 * h) ^ 2 = 2 * h ^ 2 := by rw [mul_pow, hq]
  have hsq : 0 ≤ (k - (1 + k) * h) ^ 2 - 2 * k * h ^ 2 := by
    rw [← pow_two (Real.sqrt 2 * h), ← pow_two (k - (1 + k) * h), he] at hA2
    nlinarith only [hA2, mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg h)]
  have hlin : 0 ≤ 2 * k - 4 * h ^ 2 := by
    have hh2 : h ≤ 1/2 := by linarith
    nlinarith only [hk, mul_nonneg hh0 (sub_nonneg.mpr hh2), hh2]
  let p := k + (1 + k) * x + 2 * x ^ 2
  let m := k - (1 + k) * x + 2 * x ^ 2
  have hpos : 0 ≤ 2 * x ^ 2 * ((k - (1 + k) * h) ^ 2 - 2 * k * h ^ 2 +
      (2 * k - 4 * h ^ 2) * x ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x))
      (add_nonneg hsq (mul_nonneg hlin (sq_nonneg x)))
  have heq : k * ((h + x) ^ 2 * m + (h - x) ^ 2 * p) - 2 * h ^ 2 * (p * m) =
      2 * x ^ 2 * ((k - (1 + k) * h) ^ 2 - 2 * k * h ^ 2 +
        (2 * k - 4 * h ^ 2) * x ^ 2) := by
    dsimp [p, m]
    ring
  change 2 * h ^ 2 / k ≤ (h + x) ^ 2 / p + (h - x) ^ 2 / m
  have hp' : 0 < p := hp
  have hm' : 0 < m := hm
  rw [div_add_div _ _ hp'.ne' hm'.ne']
  apply (div_le_div_iff₀ hkpos (mul_pos hp' hm')).2
  linarith only [heq, hpos]

theorem polar_slice_cap_antitone (a k0 k : ℝ) (ha : 0 ≤ a) (ha0 : a ≤ k0)
    (hk0 : 0 < k0) (hk : k0 ≤ k) :
    1 - (k - a) ^ 2 / (2 * k) ≤ 1 - (k0 - a) ^ 2 / (2 * k0) := by
  have hfirst : 0 ≤ k - k0 := sub_nonneg.mpr hk
  have hsecond : 0 ≤ k*k0 - a^2 := by
    have h := mul_le_mul ha0 (ha0.trans hk) ha (le_of_lt hk0)
    nlinarith only [h]
  have he : (k - a) ^ 2 * k0 - (k0 - a) ^ 2 * k = (k-k0)*(k*k0-a^2) := by ring
  have hp := mul_nonneg hfirst hsecond
  have hdiv : (k0 - a) ^ 2 / (2 * k0) ≤ (k - a) ^ 2 / (2 * k) := by
    apply (div_le_div_iff₀ (by positivity) (by linarith)).2
    linarith only [he, hp]
  linarith only [hdiv]

/-- Value at the end of the rational drift integral and a lower ratio bound. -/
theorem bridge_drift_normalized_integral :
    let r : ℝ := 7/10
    let a : ℝ := 3/20
    let b : ℝ := 19/100
    let c : ℝ := 9/25
    let m : ℝ := 723/1000
    let v := ((2*r^3-(r-a)^3-(r-b)^3-(r-c)^3)/6 +
        (m-r)*(2*r^2-(r-a)^2-(r-b)^2-(r-c)^2)/2)/m
    v = 204719/2410000 ∧ (4/25)*m^2 < v := by norm_num

theorem bridge_drift_not_increase_core (k : ℝ) (hk : 43/50 ≤ k) (hk1 : k ≤ 1) :
    (96193/35152)*(29/70)*(1-k) + (19/100)*(1-k) ≤ (233/104)*(8/25)*(1-k^2) := by
  have hconst : (96193/35152 : ℝ)*(29/70) + 19/100 ≤ (233/104)*(8/25)*(1+43/50) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ (233/104)*(8/25))
  have hcoef : (96193/35152 : ℝ)*(29/70) + 19/100 ≤ (233/104)*(8/25)*(1+k) := by linarith
  have h := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hk1)
  nlinarith only [h]

theorem bridge_analytic_uniform_clear_cap :
    (96193/35152 : ℝ)*(2*Real.sqrt 2-2) < 2266981/1000000 := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq : (2 : ℝ) < (1414213563/1000000000)^2 := by norm_num
  have hr : Real.sqrt 2 < (1414213563/1000000000 : ℝ) := by
    by_contra! h
    have hw := mul_le_mul h h (by norm_num : (0 : ℝ) ≤ 1414213563/1000000000) (Real.sqrt_nonneg _)
    nlinarith only [hw, hs, hsq]
  linarith only [hr]

theorem bridge_shallow_height_cap :
    (96193/35152 : ℝ) * (1 - (1 + 99/100 - 99/70)^2 / (2 * (99/100))) +
      (1/50)/(99/100) < (2299/1000 : ℝ) := by norm_num

theorem bridge_short_end_sum (a e : ℝ) : (a + e)^2/2 + (a - e)^2/2 = a^2 + e^2 := by ring

private theorem abs_pair_from_dominant (a b : ℝ) (h : |b| ≤ |a|) :
    |a + b| + |a - b| = 2 * |a| := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h ⊢
    have ⟨hm, hp⟩ := abs_le.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ a+b), abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [abs_of_nonpos ha'] at h ⊢
    have ⟨hm, hp⟩ := abs_le.mp h
    rw [abs_of_nonpos (by linarith : a+b ≤ 0), abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring

theorem bridge_shared_end_headroom (a b : ℝ) :
    (|a + b| + |a - b|) / 2 = max |a| |b| := by
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h, add_comm a b, abs_sub_comm a b, abs_pair_from_dominant b a h]
    ring
  · rw [max_eq_left h, abs_pair_from_dominant a b h]
    ring

/-- The two end caps share the budget through the convexity bounds at its endpoints. -/
theorem bridge_end_allocation (H a b fa gb fH gH : ℝ) (hH : 0 < H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : a + b ≤ H) (hfa : fa ≤ a/H * fH) (hgb : gb ≤ b/H * gH)
    (hf : 0 ≤ fH) : fa + gb ≤ max fH gH := by
  have hm : 0 ≤ max fH gH := hf.trans (le_max_left _ _)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left fH gH) (div_nonneg ha hH.le)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right fH gH) (div_nonneg hb hH.le)
  have h3 : a/H + b/H ≤ 1 := by rw [← add_div]; exact (div_le_one hH).mpr hsum
  have h4 := mul_le_mul_of_nonneg_right h3 hm
  rw [add_mul, one_mul] at h4
  linarith only [hfa, hgb, h1, h2, h4]

private noncomputable def endMoment (a b h : ℝ) : ℝ :=
  (h^3 - (max 0 (h-a))^3 - (max 0 (h-b))^3 + (max 0 (h-a-b))^3) / (6*a*b)

theorem bridge_two_mark_split_example :
    let first := endMoment (14184/14375) (2887/14375)
    let second := endMoment (13512/14375) (5191/14375)
    first (2/5) = 57721519/1223370000 ∧ 4/125 < first (2/5) ∧
    second (2/5) = 36589231/1165410000 ∧ second (2/5) < 4/125 ∧
    first (1/5) < 2/125 ∧ second (1/5) < 2/125 := by
  norm_num [endMoment, max_def]

theorem bridge_reciprocal_yaw_split_example :
    (129/40 : ℝ) - 4 + ((5/4)+(4/5))/2 = 1/4 ∧
    (1/4 : ℝ)^2 / (2*(5/4)) < 4/125 ∧ 4/125 < (1/4 : ℝ)^2 / (2*(4/5)) ∧
    (1/8 : ℝ)^2 / (2*(5/4)) < 2/125 ∧ (1/8 : ℝ)^2 / (2*(4/5)) < 2/125 := by
  norm_num

theorem bridge_short_end_cap :
    (96193/35152 : ℝ) * (1 - (1 + 999/1000 - 99/70)^2 / (2 * (999/1000))) +
      (1/6+1/1000)^2 + (50/999)^2 < (2299/1000 : ℝ) := by norm_num

private noncomputable def productIntegral (f g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b-a)/6 * (2*f a*g a + f a*g b + f b*g a + 2*f b*g b)

private noncomputable def sampleWidth (u : ℝ) : ℝ := min 1 (2*(707/1000 - |u|))

private noncomputable def sampleLength (d u : ℝ) : ℝ := 2*(min 2 (d-u) - max 0 (d-u-707/500))

theorem bridge_centered_example_raw :
    let p := productIntegral sampleWidth (sampleLength (5/3))
    let core := p (-1/2) (-1/3) + p (-1/3) (-207/1000) + p (-207/1000) 0 +
      p 0 (207/1000) + p (207/1000) (379/1500) + p (379/1500) (1/2)
    let ends := 2 * productIntegral (fun u => 1/2+707/1000+u) (fun u => 5/3-u-2) (-1/2) (-1/3)
    core = 71638713/31250000 ∧ ends = 6863/324000 ∧ 231/100 < core + ends := by
  norm_num [productIntegral, sampleWidth, sampleLength, min_def, max_def]

theorem bridge_larger_intercept_example_raw :
    let p := productIntegral sampleWidth (sampleLength (19/10))
    let core := p (-1/2) (-207/1000) + p (-207/1000) (-1/10) + p (-1/10) 0 +
      p 0 (207/1000) + p (207/1000) (243/500) + p (243/500) (1/2)
    let ends := 2 * productIntegral (fun u => 1/2+707/1000+u) (fun u => 19/10-u-2) (-1/2) (-1/10)
    core + ends = 3553077667/1500000000 ∧ 59/25 < core + ends := by
  norm_num [productIntegral, sampleWidth, sampleLength, min_def, max_def]

theorem bridge_polygon_model_coefficients :
    (399/401 : ℝ)^2 + (24/401)^2 + (32/401)^2 = 1 ∧
    (2491/2509 : ℝ)^2 + (300/2509)^2 = 1 ∧
    (40049/39951 : ℝ)^2 = 1 + (2800/39951)^2 := by norm_num

theorem bridge_polygon_model_intercept_range :
    (4/3 : ℝ) < 2/(399/401) - 1/10 - 14/25 - 2/125 ∧
    (71/50 : ℝ) + 14/25 + 1/125 < 2 ∧
    (40049/39951 : ℝ)*(2791/2509)/2 < 14/25 ∧
    (32/399 : ℝ)*(707107/1000000)+(2800/39951)*(2791/2509)/2 < 1/10 ∧
    (1414214/1000000 : ℝ)*(40049/39951) < 71/50 := by norm_num

theorem axial_bridge_position_ranges (d e a b r c : ℝ)
    (he : 0 ≤ e) (hr : r ≤ 708522/1000000) (hc : c ≤ 1414214/1000000)
    (hdlo : 3/2+e-2/1000 ≤ d) (hdhi : d ≤ 1/2+c+2/1000)
    (halo : d-c-2/1000-r ≤ a) (hahi : a ≤ d-2-e+2/1000+r)
    (hb : 2*(r-max 0 (|b|-1/2)) ≥ 2-c+e-4/1000) :
    1498/1000 ≤ d ∧ d ≤ 1917/1000 ∧ e ≤ 420/1000 ∧
    -630/1000 ≤ a ∧ a ≤ 630/1000 ∧ |b| ≤ 920/1000 := by
  have hb' : |b|-1/2 ≤ max 0 (|b|-1/2) := le_max_right _ _
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  linarith only [hb, hb', hr, hc, he]

theorem axial_bridge_interval_constants :
    (1414214/1000000 : ℝ)*(501/1000) < 708522/1000000 ∧
    1 < (5/13 : ℝ)*(8/13)*(17/4) ∧ 1 < (6/13 : ℝ)*(7/13)*(17/4) := by norm_num

/-- Integrating the product of two affine widths via their endpoint values. -/
theorem affine_product_endpoint_formula (f₀ f₁ g₀ g₁ : ℝ) :
    f₀*g₀ + (f₀*(g₁-g₀)+g₀*(f₁-f₀))/2+(f₁-f₀)*(g₁-g₀)/3 =
      (2*f₀*g₀+f₀*g₁+f₁*g₀+2*f₁*g₁)/6 := by ring

theorem near_parallel_uniform_margin :
    let r : ℝ := 3/1000
    let k : ℝ := 999995/1000000
    let kap : ℝ := 987/1000
    let t : ℝ := 569/500
    let z := (707107/1000000+3*r)/k
    let area := 1-2*(1-z)^2
    let width := (1+(1414214/1000000)*(1/k-1)+6*r/k)*(1082393/1000000)
    let tail := 1-(1414213/1000000)*t+3*t^2/4-(543179/1000000)/2
    k^2 < 1-r^2 ∧ kap^2 < 1-(15976/100000)^2 ∧ (15976/100000)/kap < 1/6 ∧
    (1414213/1000000 : ℝ)^2 < 2 ∧ 2 < (1414214/1000000 : ℝ)^2 ∧
    1 < 2*(707107/1000000 : ℝ)^2 ∧
    4 < (1082393/1000000 : ℝ)^2*(2+1414213/1000000) ∧
    (543179/1000000 : ℝ)^2 < t^2-1 ∧ 1 < t ∧ t^2 < 2 ∧ z < 1 ∧
    1/k+18*r^2/k^2+area*(2*t/kap-1)+2*width*tail/kap^2 < 229997/100000 := by
  norm_num

theorem near_parallel_exceptional_margin :
    let k : ℝ := 999975/1000000
    let r : ℝ := 7/1000
    let s : ℝ := (987/1000)*(3999/1000)
    let t : ℝ := (987/1000)*(2161/1000)/2
    k^2 < 1-r^2 ∧ 1 < t ∧ 0 < s-t ∧
    t^2 < (s-t)^2*(t^2-1) ∧ 1/k < 2161/1000 := by norm_num

/-- The unconditional lower moment used in the plateau branch of the
diagonal intercept comparison. -/
theorem diagonal_gap_plateau_moment (a : ℝ) (ha : 0 < a) :
    3/125 < a/12-(7/25)/2+((7/25)^2+1/12)/(2*a) := by
  have hm : 0 < 12*a := by positivity
  apply (mul_lt_mul_iff_left₀ hm).mp
  field_simp [ne_of_gt ha]
  nlinarith only [sq_nonneg (a-(123/125))]

theorem diagonal_gap_corner_margins :
    (1414214/1000000 : ℝ)-(987/1000)*(23/20) < 7/25 ∧
    (129/100 : ℝ)^2 < 2-4*(7/25)^2 ∧
    0 < 2-4*(7/25 : ℝ)^2 + 4*(7/25)*(129/100)-3 := by norm_num

theorem off_bisector_clear_capacity_margins :
    let cap : ℝ := 12006872330206872619319695170442471292863 /
      5860708163470952058206523749333911142400
    (8200/8319 : ℝ)+(14/25)*(27/365) > 1 ∧
    cap < 2049/1000 ∧
    (5460/6205 : ℝ)*(58/25-cap) > 23/100 := by
  norm_num

end OrourkeSofa
