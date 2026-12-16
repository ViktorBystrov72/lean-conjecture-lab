import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace OrourkeSofa

/-- At the first height-five crossing the projected chord has passed
the upper endpoint of the required yaw interval. -/
theorem long_chord_height_ratio (a x : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : x ≤ 1 + 9 * Real.sqrt 2 / 7 + (4 * Real.sqrt 2 / 7) * a) :
    x < 3 / 4 * (4 + a) := by
  have hr : Real.sqrt 2 < 10 / 7 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hp := mul_le_mul_of_nonneg_right hr.le ha
  linarith

/-- The compulsory diagonal only needs the ratio of the two projected
components to be below one at the first high endpoint. -/
theorem chord_diagonal_short_length (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1+(153+80*a)*Real.sqrt 2/103 < 16/5+a := by
  have hr : Real.sqrt 2 < 14143/10000 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hcoef : 0 < 153+80*a := by linarith
  have hterm : (153+80*a)*Real.sqrt 2/103 < (153+80*a)*(14143/10000)/103 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hr hcoef) (by norm_num : (0 : ℝ) < 103)
  calc
    1+(153+80*a)*Real.sqrt 2/103 < 1+(153+80*a)*(14143/10000)/103 := by
      linarith
    _ ≤ 16/5+a := by linarith

/-- The transverse corner contact limits the two equal projected chord
components to four. The remaining component has magnitude at most one. -/
theorem long_chord_diameter_at_corner (D H Z c : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hc : H - 2 ≤ c) (hc' : c ≤ 2) (hZ : Z^2 ≤ 1) (hDsq : D^2 = 2 * H^2 + Z^2) :
    D ≤ Real.sqrt 33 := by
  have hH' : H ≤ 4 := by linarith
  have hHsq : H^2 ≤ (4 : ℝ)^2 := (sq_le_sq₀ hH (by norm_num)).2 hH'
  apply (sq_le_sq₀ hD (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (by norm_num), hDsq]
  linarith

/-- A shorter diametral pair excludes every point in the distant exterior
wing at its compulsory diagonal. -/
theorem short_diameter_wing_separation (D h H M : ℝ)
    (hD : 0 ≤ D) (hD' : D ≤ 9/2) (hh : 1 ≤ h) (hH : h ≤ H)
    (hparam : D^2 = 2*h^2+1) (hM : 3999/1000 ≤ M) :
    D^2 < M^2+(H-1)^2 := by
  have hD₂ := (sq_le_sq₀ hD (by norm_num : (0 : ℝ) ≤ 9/2)).2 hD'
  have hh₂ : h^2 ≤ 77/8 := by nlinarith
  have hb : h < 25/8 := by
    apply (sq_lt_sq₀ (by linarith) (by norm_num : (0 : ℝ) ≤ 25/8)).1
    nlinarith
  have hm₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3999/1000) (by linarith)).2 hM
  have hgap := (sq_le_sq₀ (by linarith : 0 ≤ h-1) (by linarith : 0 ≤ H-1)).2
    (show h-1 ≤ H-1 by linarith)
  nlinarith only [hparam, hh₂, hb, hm₂, hgap]

theorem near_centered_diameter_constants :
    2*(2993/1000 : ℝ)^2+1 < (87/20)^2 ∧
    2*(301/100 : ℝ)^2+1 < (4373/1000)^2 ∧
    (4373/1000 : ℝ) < 9/2 ∧
    2*(301/100 : ℝ)^2+(895/1000)^2 < (87/20)^2 ∧
    (983/1000 : ℝ)*(101/100) < 993/1000 ∧
    1 < (983/1000 : ℝ)^2+(184/1000)^2 ∧
    (1792315/1000000 : ℝ) < 9/5 := by
  norm_num

theorem near_parallel_diameter_tube_constants :
    (33 : ℝ) < (23/4)^2 ∧
    (999999/1000000 : ℝ)^2 < 1-(1/1000)^2 ∧
    1/(999999/1000000 : ℝ)-1 < 2/1000000 ∧
    2*(504875/1000000 : ℝ)^2 < 1 ∧
    (1/2 : ℝ)+1/500+(23/4)*(1/1000)/2+2/1000000 < 505/1000 := by
  norm_num

private def bernstein (a b c d e T : ℝ) : ℝ :=
  a * (1 - T)^4 + b * 4 * T * (1 - T)^3 + c * 6 * T^2 * (1 - T)^2 +
    d * 4 * T^3 * (1 - T) + e * T^4

private theorem bernstein_positive (a b c d e T : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e)
    (hT : 0 ≤ T) (hT' : T ≤ 1) : 0 < bernstein a b c d e T := by
  unfold bernstein
  rcases lt_or_eq_of_le hT' with hlt | rfl
  · have : 0 < 1 - T := sub_pos.mpr hlt
    positivity
  · simpa using he

private noncomputable def ellipsePolynomial (T : ℝ) : ℝ :=
  15 * ((2 + 10 * T / 21)^2 - (49 / 100) * (1 - T^2))^2 -
    32 * (1 + 29 * T / 42)^2 * ((2 + 10 * T / 21)^2 + (49 / 100) * (1 - T^2))

private theorem ellipse_polynomial (T : ℝ) (hT : 0 ≤ T) (hT' : T ≤ 1) :
    0 < ellipsePolynomial T := by
  rcases le_or_gt T (3 / 4) with h | h
  · have hidentity : ellipsePolynomial T =
      bernstein (82243 / 2000) (421361 / 14000) (83389493 / 4704000)
        (10182129 / 1568000) (3180238547 / 1229312000) (4 * T / 3) := by
      unfold ellipsePolynomial bernstein
      ring
    rw [hidentity]
    exact bernstein_positive _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
  · have hidentity : ellipsePolynomial T =
      bernstein (3180238547 / 1229312000) (1184541263 / 921984000) (826308547 / 1037232000)
        (8764057 / 6482700) (627328 / 194481) (4 * T - 3) := by
      unfold ellipsePolynomial bernstein
      ring
    rw [hidentity]
    exact bernstein_positive _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith)

private theorem wall_margin (a p u n : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hn : 0 ≤ n) (hu : u = (21 / 29) * n)
    (h : 1 + n < (a + (20 / 29) * n) * p) :
    1 < a * p - u * Real.sqrt (1 - p^2) := by
  let z := Real.sqrt (1 - p^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzs : z^2 = 1 - p^2 := Real.sq_sqrt (by nlinarith)
  have hcs : ((21 / 29 : ℝ) * z + (20 / 29 : ℝ) * p)^2 ≤ 1 := by
    nlinarith only [hzs, sq_nonneg ((20 / 29 : ℝ) * z - (21 / 29 : ℝ) * p)]
  have hsum : (21 / 29 : ℝ) * z + (20 / 29 : ℝ) * p ≤ 1 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).1 (by simpa using hcs)
  have hprod := mul_le_mul_of_nonneg_right hsum hn
  rw [show Real.sqrt (1 - p^2) = z from rfl, hu]
  linarith [show ((21 / 29 : ℝ) * z + (20 / 29 : ℝ) * p) * n ≤ n by simpa using hprod]

/-- The two positive projected components at the baseline length four
can be chosen with both strict wall margins on the entire axial ellipse. -/
theorem long_chord_ellipsoid_margins (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hcirc : s^2 = (49 / 100) * (1 - (2 * u)^2)) :
    ∃ p q : ℝ, 0 ≤ q ∧ q ≤ p ∧ p < Real.sqrt 14 / 4 ∧
      p^2 + q^2 = 15 / 16 ∧
      1 < (2 - s) * p - u * Real.sqrt (1 - p^2) ∧
      1 < (2 + s) * q - u * Real.sqrt (1 - q^2) := by
  have hs' : s ≤ 7 / 10 := (sq_le_sq₀ hs (by norm_num)).1 (by nlinarith [sq_nonneg u])
  have hu' : u ≤ 1 / 2 := (sq_le_sq₀ hu (by norm_num)).1 (by nlinarith [sq_nonneg s])
  let n : ℝ := 29 * u / 21
  let B : ℝ := 2 + (20 / 29) * n
  let l := (1 + n) / (B - s)
  let r := (1 + n) / (B + s)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have hm : 0 < B - s := by linarith
  have hp : 0 < B + s := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrl : r ≤ l := by
    unfold r l
    exact div_le_div_of_nonneg_left (by positivity) hm (by linarith)

  have hpoly := ellipse_polynomial (2 * u) (by linarith) (by linarith)
  unfold ellipsePolynomial at hpoly
  rw [← hcirc] at hpoly
  have hB_eq : B = 2 + 10 * (2 * u) / 21 := by dsimp [B, n]; ring
  have hn_eq : n = 29 * (2 * u) / 42 := by dsimp [n]; ring
  rw [← hB_eq, ← hn_eq] at hpoly
  have hiden : (B^2 - s^2)^2 * (l^2 + r^2) = 2 * (1 + n)^2 * (B^2 + s^2) := by
    unfold l r
    field_simp [ne_of_gt hm, ne_of_gt hp]
    ring
  have hnorm : l^2 + r^2 < 15 / 16 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (B^2 - s^2))
    rw [hiden]
    linarith only [hpoly]
  have hrl_sq : r^2 ≤ l^2 := (sq_le_sq₀ hr.le hl.le).2 hrl
  have hr_sq : r^2 < 15 / 32 := by linarith
  have hcauchy : ((9 / 10 : ℝ) * s + (11 / 21 : ℝ) * u)^2 ≤
      (63 / 100 : ℝ)^2 + (11 / 42 : ℝ)^2 := by
    nlinarith only [hcirc, sq_nonneg ((63 / 100 : ℝ) * (2 * u) - (11 / 42 : ℝ) * (10 * s / 7))]
  have hlinear : (9 / 10 : ℝ) * s + (11 / 21 : ℝ) * u < 4 / 5 := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).1
    exact hcauchy.trans_lt (by norm_num)
  have hl90 : l < 9 / 10 := by
    unfold l
    apply (div_lt_iff₀ hm).2
    dsimp [B, n]
    linarith only [hlinear]

  let a := Real.sqrt (15 / 32)
  let b := Real.sqrt (15 / 16 - r^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a^2 = 15 / 32 := Real.sq_sqrt (by norm_num)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b^2 = 15 / 16 - r^2 := Real.sq_sqrt (by linarith)
  have hab : a < b := (sq_lt_sq₀ ha hb).1 (by linarith)
  have hlb : l < b := (sq_lt_sq₀ hl.le hb).1 (by linarith)
  have ha90 : a < 9 / 10 := (sq_lt_sq₀ ha (by norm_num)).1 (by rw [ha_sq]; norm_num)
  have hint : max l a < min (9 / 10) b :=
    max_lt (lt_min hl90 hlb) (lt_min ha90 hab)
  obtain ⟨p, hplo, hphi⟩ := exists_between hint
  have hlp : l < p := (le_max_left _ _).trans_lt hplo
  have hap : a < p := (le_max_right _ _).trans_lt hplo
  have hpb : p < b := hphi.trans_le (min_le_right _ _)
  have hp90 : p < 9 / 10 := hphi.trans_le (min_le_left _ _)
  have hppos : 0 < p := hl.trans hlp
  have hpsq : p^2 < b^2 := (sq_lt_sq₀ hppos.le hb).2 hpb
  let q := Real.sqrt (15 / 16 - p^2)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hqsq : q^2 = 15 / 16 - p^2 := Real.sq_sqrt (by linarith [sq_nonneg r])
  have hrq : r < q := (sq_lt_sq₀ hr.le hq).1 (by linarith)
  have hqp : q ≤ p := (sq_le_sq₀ hq hppos.le).1 (by
    have := (sq_lt_sq₀ ha hppos.le).2 hap
    linarith)
  have hpangle : p < Real.sqrt 14 / 4 := by
    have hroot : (18 / 5 : ℝ) < Real.sqrt 14 := by
      apply (Real.lt_sqrt (by norm_num)).2
      norm_num
    linarith
  have hl_test := (div_lt_iff₀ hm).1 hlp
  have hr_test := (div_lt_iff₀ hp).1 hrq
  have hunit : u = (21 / 29 : ℝ) * n := by dsimp [n]; ring
  refine ⟨p, q, hq, hqp, hpangle, by linarith, ?_, ?_⟩
  · apply wall_margin (2 - s) p u n hppos.le (by linarith) hn hunit
    dsimp [B] at hl_test
    linarith only [hl_test]
  · apply wall_margin (2 + s) q u n hq (by linarith) hn hunit
    dsimp [B] at hr_test
    linarith only [hr_test]

/-- A common world-aligned ellipsoid fits each chord-aligned hole when
the vertical component of the chord is at least its baseline length. -/
theorem chord_ellipsoid_height_form (c s x y : ℝ) (h : s^2 + c^2 = 1) :
    c^2 * (x^2 + y^2 - (24 / 49) * (s * x + c * y)^2) ≤ x^2 + (49 / 73) * y^2 := by
  let r : ℝ := 24 / 49
  let k : ℝ := 49 / 73
  have hscale : 0 < 1 + r * c^2 := by dsimp [r]; positivity
  have hid :
      (1 + r * c^2) * (x^2 + k * y^2 - c^2 * (x^2 + y^2 - r * (s*x + c*y)^2)) =
        (s * (1 + r * c^2) * x + r * c^3 * y)^2 + k * s^2 * y^2 := by
    dsimp [r, k]
    ring_nf
    have hs : s^2 = 1 - c^2 := by linarith only [h]
    rw [hs]
    ring
  change c^2 * (x^2 + y^2 - r * (s * x + c * y)^2) ≤ x^2 + k * y^2
  have hnonneg : 0 ≤
      (1 + r * c^2) * (x^2 + k * y^2 - c^2 * (x^2 + y^2 - r * (s*x + c*y)^2)) := by
    rw [hid]
    have hk : 0 ≤ k := by dsimp [k]; norm_num
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg hscale)

/-- Rational bounds used to add the robust geometric margins in the
near-diameter mask. -/
theorem near_diameter_margin :
    3 * Real.sqrt (2 / 10000000) + 70 * (2 / 10000000) < 1 / 500 := by
  have hs : Real.sqrt (2 / 10000000) < 1 / 2000 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  linarith

theorem near_diameter_semiaxes (D : ℝ) (hD : (574456 / 100000 : ℝ) - 2 / 10000000 ≤ D) :
    (201 / 200) * (143 / 100) < (17 / 40) * D - 1 ∧
      (201 / 200) * (114 / 100) < (3 / 8) * D - 1 := by
  constructor <;> linarith

/-- Rational inputs to the chord-section volume bound for D at least 5.74. -/
theorem chord_section_enclosures :
    (39967 / 10000 : ℝ)^2 < ((287 / 50 : ℝ)^2 - 1) / 2 ∧
    (9734 / 10000 : ℝ)^2 < (287 / 50 : ℝ)^2 - 32 ∧
    (499999 / 500000 : ℝ)^2 < 1 - 2 * (19 / 2500 : ℝ)^2 / (287 / 50 : ℝ)^2 ∧
    (29 / 500 : ℝ)^2 > (33 / 10000 : ℝ) + 2 * (1 - 499999 / 500000) := by
  norm_num

/-- Numerical margin in the triangle test for alignment with any tube. -/
theorem long_triangle_axis_margin :
    (2 : ℝ) - 191^2 / 20000 <
      (111*(45/8)/160 - (2/(45/8))/(1-2/(45/8)^2)) / 20 := by
  norm_num

theorem mixed_bridge_disk_margin (b : ℝ) (h₁ : 1/8 ≤ b) (h₂ : b ≤ 1) :
    (3/8 : ℝ)^2 + (7/20 : ℝ)^2 < (1/2+3*b/8)^2 - b^2/4 := by
  have prod := mul_nonneg (sub_nonneg.mpr h₁)
    (show 0 ≤ 3/8 - 7*(b+1/8)/64 by linarith only [h₂])
  nlinarith only [prod]

theorem outer_bridge_disk_margin (s : ℝ) (h₁ : 1/4 ≤ s) (h₂ : s ≤ 2) :
    2*(3/8 : ℝ)^2 < (1/2+3*s/8)^2 - (s-1/4)^2/4 := by
  have prod := mul_nonneg (sub_nonneg.mpr h₁)
    (show 0 ≤ 1/2 - 7*(s+1/4)/64 by linarith only [h₂])
  nlinarith only [prod]

/-- A mixed chord still covers its quadrant when its short wing depth is
reduced to the lower bound forced by a four-point contact balance. -/
theorem mixed_bridge_disk_margin_contact (b : ℝ) (h₁ : 3/37 ≤ b) (h₂ : b ≤ 1) :
    (3/8 : ℝ)^2 + (7/20)^2 < (1/2+3*b/8)^2 - b^2/4 := by
  have hbase : (3/8 : ℝ)^2 + (7/20)^2 <
      (1/2+3*(2/25)/8)^2 - (2/25)^2/4 := by norm_num
  have hlow : (2/25 : ℝ) ≤ b := by norm_num at h₁ ⊢; linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hlow)
    (show 0 ≤ 3/8 - 7*(b+2/25)/64 by linarith only [h₂])
  nlinarith [hbase, hprod]

/-- The fourth bridge chord covers its quadrant when both edge depths sum
to at least three tenths; the height error is bounded by half that sum. -/
theorem outer_bridge_disk_margin_contact (u : ℝ)
    (h₁ : 3/10 ≤ u) (h₂ : u ≤ 2) :
    2*(3/8 : ℝ)^2 < (1/2+3*u/8)^2 - (u/2)^2 := by
  have hfac : (10 : ℝ) ≤ 24 - 7*u := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfac (show 0 ≤ u by linarith)
  have hnum : 0 < u*(24-7*u)-2 := by nlinarith [hmul, h₁]
  have hidentity : (1/2+3*u/8)^2 - (u/2)^2 - 2*(3/8 : ℝ)^2 =
      (u*(24-7*u)-2)/64 := by ring
  have hmargin : 0 < (1/2+3*u/8)^2 - (u/2)^2 - 2*(3/8 : ℝ)^2 := by
    rw [hidentity]
    exact div_pos hnum (by norm_num)
  linarith

/-- The first-order balance at an interior relaxation obstruction forces
both edge depths above 3/37 and their sum above 3/10 in the central range. -/
theorem bridge_contact_parameter_bounds (c d alpha beta lam mu : ℝ)
    (hc : 3/10 ≤ c) (hd : 3/10 ≤ d)
    (ha : 0 < alpha) (hb : 0 < beta)
    (ha' : alpha ≤ 1) (hb' : beta ≤ 1)
    (hlam : lam = c/alpha) (hmu : mu = d/beta)
    (hbudget : lam+mu ≤ 4) :
    3/37 ≤ alpha ∧ 3/37 ≤ beta ∧ 3/10 ≤ alpha+beta := by
  have hmu_min : (3/10 : ℝ) ≤ mu := by
    rw [hmu]
    apply (le_div_iff₀ hb).2
    nlinarith
  have hlam_max : lam ≤ 37/10 := by linarith
  have hdiv_a : c/alpha ≤ 37/10 := by rw [← hlam]; exact hlam_max
  have hprod_a : c ≤ (37/10 : ℝ)*alpha := (div_le_iff₀ ha).1 hdiv_a
  have ha_min : (3/37 : ℝ) ≤ alpha := by nlinarith
  have hlam_min : c ≤ lam := by
    rw [hlam]
    apply (le_div_iff₀ ha).2
    nlinarith
  have hmu_max : mu ≤ 37/10 := by linarith
  have hdiv_b : d/beta ≤ 37/10 := by rw [← hmu]; exact hmu_max
  have hprod_b : d ≤ (37/10 : ℝ)*beta := (div_le_iff₀ hb).1 hdiv_b
  have hb_min : (3/37 : ℝ) ≤ beta := by nlinarith
  have habsum : 0 < alpha+beta := add_pos ha hb
  have habprod : 0 < alpha*beta := mul_pos ha hb
  have hrecip : 4/(alpha+beta) ≤ 1/alpha+1/beta := by
    calc
      4/(alpha+beta) ≤ (alpha+beta)/(alpha*beta) := by
        apply (div_le_div_iff₀ habsum habprod).2
        nlinarith [sq_nonneg (alpha-beta)]
      _ = 1/alpha+1/beta := by field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have hca : (3/10 : ℝ)/alpha ≤ c/alpha :=
    div_le_div_of_nonneg_right hc (le_of_lt ha)
  have hdb : (3/10 : ℝ)/beta ≤ d/beta :=
    div_le_div_of_nonneg_right hd (le_of_lt hb)
  have hrecip_scaled := mul_le_mul_of_nonneg_left hrecip (by norm_num : (0 : ℝ) ≤ 3/10)
  have hsum_scaled : (3/10 : ℝ)*(1/alpha+1/beta) ≤ lam+mu := by
    rw [hlam, hmu]
    calc
      (3/10 : ℝ)*(1/alpha+1/beta) = (3/10)/alpha+(3/10)/beta := by ring
      _ ≤ c/alpha+d/beta := add_le_add hca hdb
  have hquot : (6/5 : ℝ)/(alpha+beta) ≤ 4 := by
    calc
      (6/5 : ℝ)/(alpha+beta) = (3/10)*(4/(alpha+beta)) := by ring
      _ ≤ (3/10)*(1/alpha+1/beta) := hrecip_scaled
      _ ≤ lam+mu := hsum_scaled
      _ ≤ 4 := hbudget
  have hsum := (div_le_iff₀ habsum).1 hquot
  refine ⟨ha_min, hb_min, ?_⟩
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Necessary first- and second-order contact data and the corridor edge
coordinates bound the shear to a compact interval in the central case. -/
theorem bridge_contact_shear_bounds (c d alpha beta lam mu k sx rz : ℝ)
    (hc : 3/10 ≤ c) (hd : 3/10 ≤ d)
    (ha : 0 < alpha) (hb : 0 < beta)
    (hlam : lam = c/alpha) (hmu : mu = d/beta)
    (hbudget : lam+mu ≤ 4)
    (hsx : sx = c*(1-beta*k)) (hsx' : sx ≤ 1)
    (hrz : rz = 1-d+alpha*k*d) (hrz' : 0 ≤ rz)
    (hP : 0 ≤ lam+mu-2*k*(c^2+d^2)-2*k^3*c^2*d^2+
      k^2*(lam*d^2+mu*c^2-4*(c^2+d^2))) :
    -(140/9 : ℝ) ≤ k ∧ k ≤ 11/4 := by
  have hcpos : 0 < c := by linarith
  have hdpos : 0 < d := by linarith
  have hlampos : 0 < lam := by rw [hlam]; positivity
  have hmupos : 0 < mu := by rw [hmu]; positivity
  rcases le_total 0 k with hkpos | hkneg
  · have hS : (9/50 : ℝ) ≤ c^2+d^2 := by nlinarith
    have hcSq : (3/10 : ℝ)^2 ≤ c^2 := by nlinarith
    have hdSq : (3/10 : ℝ)^2 ≤ d^2 := by nlinarith
    have hT : (81/10000 : ℝ) ≤ c^2*d^2 := by
      have hcd : (3/10 : ℝ)*(3/10) ≤ c*d := by
        have h1 := mul_le_mul_of_nonneg_right hc (le_of_lt hdpos)
        have h2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 3/10)
        linarith
      have hsq := mul_le_mul hcd hcd (by norm_num) (by positivity)
      nlinarith [hsq]
    have hcoeff : lam*d^2+mu*c^2-4*(c^2+d^2) ≤ -(9/25 : ℝ) := by
      rcases le_total c d with hcd | hdc
      · have hsq : c^2 ≤ d^2 := by nlinarith [sq_nonneg (d-c)]
        have hweight : lam*d^2+mu*c^2 ≤ (lam+mu)*d^2 := by
          have h := mul_nonneg (le_of_lt hmupos) (sub_nonneg.mpr hsq)
          nlinarith [h]
        have hbudget' := mul_le_mul_of_nonneg_right hbudget (sq_nonneg d)
        nlinarith [hweight, hbudget', hdSq]
      · have hsq : d^2 ≤ c^2 := by nlinarith [sq_nonneg (c-d)]
        have hweight : lam*d^2+mu*c^2 ≤ (lam+mu)*c^2 := by
          have h := mul_nonneg (le_of_lt hlampos) (sub_nonneg.mpr hsq)
          nlinarith [h]
        have hbudget' := mul_le_mul_of_nonneg_right hbudget (sq_nonneg c)
        nlinarith [hweight, hbudget', hcSq]
    have hSk := mul_le_mul_of_nonneg_right hS hkpos
    have hTk := mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ k^3)
    have hCk := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg k)
    have hPupper :
        lam+mu-2*k*(c^2+d^2)-2*k^3*c^2*d^2+
          k^2*(lam*d^2+mu*c^2-4*(c^2+d^2)) ≤
        4-(9/25 : ℝ)*k-(9/25)*k^2-(81/5000)*k^3 := by
      nlinarith [hbudget, hSk, hTk, hCk]
    by_cases hklarge : 11/4 ≤ k
    · have hk2 : (11/4 : ℝ)^2 ≤ k^2 := by
        exact (sq_le_sq₀ (by norm_num) (by linarith)).2 hklarge
      have hk3 : (11/4 : ℝ)^3 ≤ k^3 := by
        have h1 : (11/4 : ℝ)^2*(11/4) ≤ (11/4)^2*k :=
          mul_le_mul_of_nonneg_left hklarge (by positivity)
        have h2 : (11/4 : ℝ)^2*k ≤ k^2*k :=
          mul_le_mul_of_nonneg_right hk2 hkpos
        calc
          (11/4 : ℝ)^3 = (11/4)^2*(11/4) := by ring
          _ ≤ (11/4)^2*k := h1
          _ ≤ k^2*k := h2
          _ = k^3 := by ring
      have hterminal :
          4-(9/25 : ℝ)*(11/4)-(9/25)*(11/4)^2-(81/5000)*(11/4)^3 < 0 := by
        norm_num
      have hnegative : 4-(9/25 : ℝ)*k-(9/25)*k^2-(81/5000)*k^3 < 0 := by
        calc
          4-(9/25 : ℝ)*k-(9/25)*k^2-(81/5000)*k^3 ≤
              4-(9/25)*(11/4)-(9/25)*(11/4)^2-(81/5000)*(11/4)^3 := by
            nlinarith only [hklarge, hk2, hk3]
          _ < 0 := hterminal
      linarith [hP, hPupper, hnegative]
    · exact ⟨by linarith, le_of_not_ge hklarge⟩
  · have ht0 : 0 ≤ -k := by linarith
    have hsxrew : c*(1+beta*(-k)) ≤ 1 := by
      rw [hsx, show k = -(-k) by ring] at hsx'
      nlinarith [hsx']
    have hbetaRatio : beta*(-k) ≤ (1-c)/c := by
      apply (le_div_iff₀ hcpos).2
      nlinarith [hsxrew]
    have hbetaBound : beta*(-k) ≤ 7/3 := by
      have hratio : (1-c)/c ≤ (7/3 : ℝ) := by
        apply (div_le_iff₀ hcpos).2
        nlinarith [hc]
      exact le_trans hbetaRatio hratio
    have hAlphaRatio : alpha*(-k) ≤ (1-d)/d := by
      rw [hrz, show k = -(-k) by ring] at hrz'
      apply (le_div_iff₀ hdpos).2
      nlinarith [hrz']
    have hAlphaBound : alpha*(-k) ≤ 7/3 := by
      have hratio : (1-d)/d ≤ (7/3 : ℝ) := by
        apply (div_le_iff₀ hdpos).2
        nlinarith [hd]
      exact le_trans hAlphaRatio hratio
    have hAlphaScaled := mul_le_mul_of_nonneg_left hAlphaBound
      (by norm_num : (0 : ℝ) ≤ 9/70)
    have hBetaScaled := mul_le_mul_of_nonneg_left hbetaBound
      (by norm_num : (0 : ℝ) ≤ 9/70)
    have hlamLower : (9/70 : ℝ)*(-k) ≤ lam := by
      rw [hlam]
      apply (le_div_iff₀ ha).2
      nlinarith [hAlphaScaled, hc]
    have hmuLower : (9/70 : ℝ)*(-k) ≤ mu := by
      rw [hmu]
      apply (le_div_iff₀ hb).2
      nlinarith [hBetaScaled, hd]
    have htBound : -k ≤ (140/9 : ℝ) := by
      have h := add_le_add hlamLower hmuLower
      nlinarith [hbudget]
    exact ⟨by linarith [htBound], by linarith⟩

/-- In the small second-order contact range, both remaining endpoint
coordinates lie in the central three-quarter intervals needed by the
four-chord disk exclusion. -/
theorem bridge_contact_point_coordinates (c d alpha beta k : ℝ)
    (hc : 3/10 ≤ c) (hc' : c ≤ 7/10)
    (hd : 3/10 ≤ d) (hd' : d ≤ 7/10)
    (ha : 0 ≤ alpha) (ha' : alpha ≤ 1)
    (hb : 0 ≤ beta) (hb' : beta ≤ 1)
    (hklo : -(1/14 : ℝ) ≤ k) (hkhi : k ≤ 1/6) :
    1/4 ≤ c*(1-beta*k) ∧ c*(1-beta*k) ≤ 3/4 ∧
      1/4 ≤ 1-d+alpha*k*d ∧ 1-d+alpha*k*d ≤ 3/4 := by
  rcases le_total 0 k with hkpos | hkneg
  · have hbk : beta*k ≤ k := by
      calc
        beta*k ≤ 1*k := mul_le_mul_of_nonneg_right hb' hkpos
        _ = k := by ring
    have hak : alpha*k ≤ k := by
      calc
        alpha*k ≤ 1*k := mul_le_mul_of_nonneg_right ha' hkpos
        _ = k := by ring
    have hbf : 5/6 ≤ 1-beta*k := by linarith
    have hbf0 : 0 ≤ 1-beta*k := by linarith
    have hbf1 : 1-beta*k ≤ 1 := by nlinarith [mul_nonneg hb hkpos]
    have hslo0 : (3/10 : ℝ)*(5/6) ≤ c*(5/6) :=
      mul_le_mul_of_nonneg_right hc (by norm_num)
    have hslo1 : c*(5/6) ≤ c*(1-beta*k) :=
      mul_le_mul_of_nonneg_left hbf (by linarith)
    have hslo : (1/4 : ℝ) ≤ c*(1-beta*k) := by
      norm_num at hslo0
      linarith
    have hsup1 : c*(1-beta*k) ≤ c :=
      by simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hbf1 (show 0 ≤ c by linarith))
    have hsup : c*(1-beta*k) ≤ (3/4 : ℝ) := by linarith
    have hprod : 0 ≤ alpha*k*d := mul_nonneg (mul_nonneg ha hkpos) (by linarith)
    have hrlo : (1/4 : ℝ) ≤ 1-d+alpha*k*d := by nlinarith
    have haf : 5/6 ≤ 1-alpha*k := by linarith
    have hrprod0 : (3/10 : ℝ)*(5/6) ≤ d*(5/6) :=
      mul_le_mul_of_nonneg_right hd (by norm_num)
    have hrprod1 : d*(5/6) ≤ d*(1-alpha*k) :=
      mul_le_mul_of_nonneg_left haf (by linarith)
    have hrprod : (1/4 : ℝ) ≤ d*(1-alpha*k) := by
      norm_num at hrprod0
      linarith
    have hrup : 1-d+alpha*k*d ≤ (3/4 : ℝ) := by
      calc
        1-d+alpha*k*d = 1-d*(1-alpha*k) := by ring
        _ ≤ 3/4 := by linarith
    exact ⟨hslo, hsup, hrlo, hrup⟩
  · have hkneg' : k ≤ 0 := by linarith
    have ht : -k ≤ (1/14 : ℝ) := by linarith
    have hbk0 : beta*k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hkneg'
    have hbklo : k ≤ beta*k := by
      have h := mul_le_mul_of_nonpos_right hb' hkneg'
      nlinarith
    have hbf : 1 ≤ 1-beta*k := by linarith
    have hbfup : 1-beta*k ≤ (15/14 : ℝ) := by linarith
    have hbf0 : 0 ≤ 1-beta*k := by linarith
    have hslo : (1/4 : ℝ) ≤ c*(1-beta*k) := by
      have hmul := mul_le_mul_of_nonneg_left hbf (by linarith : 0 ≤ c)
      linarith [hc]
    have hsprod1 : c*(1-beta*k) ≤ (7/10 : ℝ)*(1-beta*k) :=
      mul_le_mul_of_nonneg_right hc' hbf0
    have hsprod2 : (7/10 : ℝ)*(1-beta*k) ≤ (7/10)*(15/14) :=
      mul_le_mul_of_nonneg_left hbfup (by norm_num)
    have hsup : c*(1-beta*k) ≤ (3/4 : ℝ) := by
      norm_num at hsprod2
      linarith
    have hak0 : alpha*k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hkneg'
    have haklo : k ≤ alpha*k := by
      have h := mul_le_mul_of_nonpos_right ha' hkneg'
      nlinarith
    have haf : 1 ≤ 1-alpha*k := by linarith
    have hafup : 1-alpha*k ≤ (15/14 : ℝ) := by linarith
    have haf0 : 0 ≤ 1-alpha*k := by linarith
    have hrprod1 : d*(1-alpha*k) ≤ (7/10 : ℝ)*(1-alpha*k) :=
      mul_le_mul_of_nonneg_right hd' haf0
    have hrprod2 : (7/10 : ℝ)*(1-alpha*k) ≤ (7/10)*(15/14) :=
      mul_le_mul_of_nonneg_left hafup (by norm_num)
    have hrlo : (1/4 : ℝ) ≤ 1-d+alpha*k*d := by
      have hrid : 1-d+alpha*k*d = 1-d*(1-alpha*k) := by ring
      rw [hrid]
      norm_num at hrprod2
      linarith
    have hrup : 1-d+alpha*k*d ≤ (3/4 : ℝ) := by
      have hprod := mul_le_mul_of_nonneg_left (show 0 ≤ 1-alpha*k by linarith)
        (show 0 ≤ d by linarith)
      nlinarith [hd]
    exact ⟨hslo, hsup, hrlo, hrup⟩

/-- Central contact endpoints are retained whenever the two signed shear
products stay in their small interval, without bounds on the factors alone. -/
theorem bridge_contact_product_coordinates (c d alphaK betaK : ℝ)
    (hc : 3/10 ≤ c) (hc' : c ≤ 7/10)
    (hd : 3/10 ≤ d) (hd' : d ≤ 7/10)
    (ha : -(1/14 : ℝ) ≤ alphaK) (ha' : alphaK ≤ 1/6)
    (hb : -(1/14 : ℝ) ≤ betaK) (hb' : betaK ≤ 1/6) :
    1/4 ≤ c*(1-betaK) ∧ c*(1-betaK) ≤ 3/4 ∧
      1/4 ≤ 1-d*(1-alphaK) ∧ 1-d*(1-alphaK) ≤ 3/4 := by
  have hbLo : (5/6 : ℝ) ≤ 1-betaK := by linarith
  have hbHi : 1-betaK ≤ (15/14 : ℝ) := by linarith
  have haLo : (5/6 : ℝ) ≤ 1-alphaK := by linarith
  have haHi : 1-alphaK ≤ (15/14 : ℝ) := by linarith
  have cLoBase : (1/4 : ℝ) ≤ (3/10)*(5/6) := by norm_num
  have cLo1 : (3/10 : ℝ)*(5/6) ≤ c*(5/6) :=
    mul_le_mul_of_nonneg_right hc (by norm_num)
  have cLo2 : c*(5/6) ≤ c*(1-betaK) :=
    mul_le_mul_of_nonneg_left hbLo (by linarith)
  have cHi1 : c*(1-betaK) ≤ (7/10 : ℝ)*(1-betaK) :=
    mul_le_mul_of_nonneg_right hc' (by linarith)
  have cHi2 : (7/10 : ℝ)*(1-betaK) ≤ (7/10)*(15/14) :=
    mul_le_mul_of_nonneg_left hbHi (by norm_num)
  have dLoBase : (1/4 : ℝ) ≤ (3/10)*(5/6) := by norm_num
  have dLo1 : (3/10 : ℝ)*(5/6) ≤ d*(5/6) :=
    mul_le_mul_of_nonneg_right hd (by norm_num)
  have dLo2 : d*(5/6) ≤ d*(1-alphaK) :=
    mul_le_mul_of_nonneg_left haLo (by linarith)
  have dHi1 : d*(1-alphaK) ≤ (7/10 : ℝ)*(1-alphaK) :=
    mul_le_mul_of_nonneg_right hd' (by linarith)
  have dHi2 : (7/10 : ℝ)*(1-alphaK) ≤ (7/10)*(15/14) :=
    mul_le_mul_of_nonneg_left haHi (by norm_num)
  refine ⟨le_trans cLoBase (le_trans cLo1 cLo2), ?_, ?_, ?_⟩
  · norm_num at cHi2
    exact le_trans cHi1 cHi2
  · have h := le_trans dLoBase (le_trans dLo1 dLo2)
    nlinarith
  · have h := le_trans dHi1 dHi2
    nlinarith

/-- A rational point satisfying the first- and second-order contact
inequalities shows that a fixed one-disk-per-quadrant assignment can fail.
This is not a feasible passing body. -/
theorem bridge_contact_outer_shear_sample :
    (68/125 : ℝ) = (272/155)*(31/100) ∧
    (91/200 : ℝ) = (455/206)*(103/500) ∧
    (272/155 : ℝ)+(455/206)<4 ∧
    (272/155)*(-1080443/2000000 : ℝ) =
      (455/206)*(-670633/1562500 : ℝ) ∧
    (272/155 : ℝ)+(455/206)
      -2*(-383/100)*((68/125)^2+(91/200)^2)
      -2*(-383/100)^3*(68/125)^2*(91/200)^2
      +(-383/100)^2*((272/155)*(91/200)^2+(455/206)*(68/125)^2
        -4*((68/125)^2+(91/200)^2)) =
        13247736480991463/124726562500000000 ∧
    (13247736480991463/124726562500000000 : ℝ) > 0 ∧
    (1520633/1562500 : ℝ) = (68/125)*(1-(103/500)*(-383/100)) ∧
    (9557/2000000 : ℝ) = 1-(91/200)+(31/100)*(-383/100)*(91/200) ∧
    (504961/4000000 : ℝ) < 1/4 ∧
    (2028739898381/39062500000000 : ℝ) <
      (1/2+3*(103/500)/8)^2-(103/500)^2/4 ∧
    (1183835336249/16000000000000 : ℝ) <
      (1/2+3*(31/100)/8)^2-(31/100)^2/4 ∧
    (50987491999141161/2500000000000000 : ℝ) < (4517/1000)^2 ∧
    (5551/8000 : ℝ)^2 < 4843985099141161/10000000000000000 := by
  norm_num

/-- Rational necessary-contact data for which the corner (0,0) of the central
square lies outside all four midpoint chord-ball sections. This does not assert
that a passing body realizes the contact. -/
theorem bridge_contact_four_ball_gap_rational :
    (7/10 : ℝ) = (700/641)*(641/1000) ∧
    (10000000/33257403 : ℝ) =
      (250000000000/94417767117)*(2839/25000) ∧
    (700/641 : ℝ)+(250000000000/94417767117)<4 ∧
    (700/641 : ℝ)*(-23257403/33257403 : ℝ) =
      (250000000000/94417767117)*(-721052059/2500000000 : ℝ) ∧
    (-721052059/2500000000 : ℝ) =
      (2839/25000)*(-36283/10000)*(7/10) ∧
    (-23257403/33257403 : ℝ) =
      (641/1000)*(-36283/10000)*(10000000/33257403) ∧
    (812020019985097729314758449/5031993794520772984477500000000 : ℝ)>0 ∧
    (2471052059/2500000000 : ℝ) =
      (7/10)-(-721052059/2500000000) ∧
    (1 : ℝ)-(10000000/33257403)+(-23257403/33257403)=0 ∧
    (1833884454747970441/110605485430440900 : ℝ)<(41/10)^2 ∧
    (127109159146617881771301395025271729/6912842839402556250000000000000000 : ℝ)
      <(42881/10000)^2 ∧
    (22628881/1000000 : ℝ)<(119/25)^2 ∧
    (141287342943288139481/6250000000000000000 : ℝ)<(119/25)^2 ∧
    (373589017582679641/442421941721763600 : ℝ)>1849/6400 ∧
    (10134347105962947004384505025271729/27651371357610225000000000000000000 : ℝ)
      >58637701281/160000000000 ∧
    (389/400 : ℝ)>2054019/4000000 ∧
    (24711358573288139481/25000000000000000000 : ℝ)>21354561/39062500 := by
  repeat' apply And.intro
  all_goals norm_num

/-- Exact chord lengths and squared distances from the central-square corner
(0,0) to the four projected chord midpoints. -/
theorem bridge_contact_four_ball_geometry :
    (16+(7/10 : ℝ)^2+(10000000/33257403)^2) =
      1833884454747970441/110605485430440900 ∧
    (2471052059/2500000000 : ℝ)^2+(4+2839/25000)^2+
      (1-10000000/33257403)^2 =
      127109159146617881771301395025271729/6912842839402556250000000000000000 ∧
    (1-7/10 : ℝ)^2+(4+641/1000)^2+1 =22628881/1000000 ∧
    (1-2471052059/2500000000 : ℝ)^2+
      (4+641/1000+2839/25000)^2 =
      141287342943288139481/6250000000000000000 ∧
    (7/20 : ℝ)^2+(1-10000000/66514806)^2 =
      373589017582679641/442421941721763600 ∧
    (2471052059/5000000000 : ℝ)^2+(23257403/66514806)^2 =
      10134347105962947004384505025271729/27651371357610225000000000000000000 ∧
    (17/20 : ℝ)^2+(1/2)^2 =389/400 ∧
    (4971052059/5000000000 : ℝ)^2 =
      24711358573288139481/25000000000000000000 := by
  repeat' apply And.intro
  all_goals norm_num

/-- Rational squared-distance lower bounds from the corner (0,0) exceed
upper bounds for the four midpoint-disk radii in the height-three section. -/
theorem bridge_contact_corner_distance_caps :
    (373589017582679641/442421941721763600 : ℝ) > 1849/6400 ∧
    (10134347105962947004384505025271729/27651371357610225000000000000000000 : ℝ)
      > 58637701281/160000000000 ∧
    (389/400 : ℝ) > 2054019/4000000 ∧
    (24711358573288139481/25000000000000000000 : ℝ) > 21354561/39062500 := by
  norm_num

/-- The exact rational contact sample leaves the corner (0,0) outside all
four chord-ball sections. Hence the four disks do not cover the central square
uniformly over the necessary contact domain. -/
theorem bridge_contact_four_ball_corner_outside :
    (373589017582679641/442421941721763600 : ℝ) >
        (3*Real.sqrt (16+(7/10)^2+(10000000/33257403)^2)/8-1)^2 ∧
    (10134347105962947004384505025271729/27651371357610225000000000000000000 : ℝ) >
        (3*Real.sqrt ((2471052059/2500000000)^2+(4+2839/25000)^2+
          (1-10000000/33257403)^2)/8-1)^2-(2839/50000)^2 ∧
    (389/400 : ℝ) >
        (3*Real.sqrt ((1-7/10)^2+(4+641/1000)^2+1)/8-1)^2-(641/2000)^2 ∧
    (24711358573288139481/25000000000000000000 : ℝ) >
        (3*Real.sqrt ((1-2471052059/2500000000)^2+
          (4+641/1000+2839/25000)^2)/8-1)^2-(641/1000-2839/25000)^2/4 := by
  have hd1lo : (4 : ℝ) < Real.sqrt (16+(7/10)^2+(10000000/33257403)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hd1hi : Real.sqrt (16+(7/10)^2+(10000000/33257403)^2) < 41/10 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hd2lo : (4 : ℝ) < Real.sqrt ((2471052059/2500000000)^2+
      (4+2839/25000)^2+(1-10000000/33257403)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hd2hi : Real.sqrt ((2471052059/2500000000)^2+
      (4+2839/25000)^2+(1-10000000/33257403)^2) < 42881/10000 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hd3lo : (4 : ℝ) < Real.sqrt ((1-7/10)^2+(4+641/1000)^2+1) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hd3hi : Real.sqrt ((1-7/10)^2+(4+641/1000)^2+1) < 119/25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hd4lo : (4 : ℝ) < Real.sqrt ((1-2471052059/2500000000)^2+
      (4+641/1000+2839/25000)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hd4hi : Real.sqrt ((1-2471052059/2500000000)^2+
      (4+641/1000+2839/25000)^2) < 119/25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hpq : (3*Real.sqrt (16+(7/10)^2+(10000000/33257403)^2)/8-1)^2
      < 1849/6400 := by
    have hpos : 0 ≤ 3*Real.sqrt (16+(7/10)^2+(10000000/33257403)^2)/8-1 := by
      nlinarith [hd1lo]
    have hsq := (sq_lt_sq₀ hpos (by norm_num : (0 : ℝ) ≤ 3*(41/10)/8-1)).2
      (by linarith [hd1hi])
    norm_num at hsq
    nlinarith [hsq]
  have hps : (3*Real.sqrt ((2471052059/2500000000)^2+
      (4+2839/25000)^2+(1-10000000/33257403)^2)/8-1)^2-(2839/50000)^2
      < 58637701281/160000000000 := by
    have hpos : 0 ≤ 3*Real.sqrt ((2471052059/2500000000)^2+
        (4+2839/25000)^2+(1-10000000/33257403)^2)/8-1 := by
      nlinarith [hd2lo]
    have hsq := (sq_lt_sq₀ hpos (by norm_num : (0 : ℝ) ≤ 3*(42881/10000)/8-1)).2
      (by linarith [hd2hi])
    nlinarith [hsq]
  have hrq : (3*Real.sqrt ((1-7/10)^2+(4+641/1000)^2+1)/8-1)^2-(641/2000)^2
      < 2054019/4000000 := by
    have hpos : 0 ≤ 3*Real.sqrt ((1-7/10)^2+(4+641/1000)^2+1)/8-1 := by
      nlinarith [hd3lo]
    have hsq := (sq_lt_sq₀ hpos (by norm_num : (0 : ℝ) ≤ 3*(119/25)/8-1)).2
      (by linarith [hd3hi])
    nlinarith [hsq]
  have hrs : (3*Real.sqrt ((1-2471052059/2500000000)^2+
      (4+641/1000+2839/25000)^2)/8-1)^2-(641/1000-2839/25000)^2/4
      < 21354561/39062500 := by
    have hpos : 0 ≤ 3*Real.sqrt ((1-2471052059/2500000000)^2+
        (4+641/1000+2839/25000)^2)/8-1 := by
      nlinarith [hd4lo]
    have hsq := (sq_lt_sq₀ hpos (by norm_num : (0 : ℝ) ≤ 3*(119/25)/8-1)).2
      (by linarith [hd4hi])
    nlinarith [hsq]
  exact ⟨by linarith [bridge_contact_corner_distance_caps.1, hpq],
    by linarith [bridge_contact_corner_distance_caps.2.1, hps],
    by linarith [bridge_contact_corner_distance_caps.2.2.1, hrq],
    by linarith [bridge_contact_corner_distance_caps.2.2.2, hrs]⟩

/-- Moving the slice to the `ps` chord midpoint height restores coverage of
the lower-left corner by that chord's ball in the same rational sample. -/
theorem bridge_contact_shifted_ps_disk_covers_corner :
    (10134347105962947004384505025271729/27651371357610225000000000000000000 : ℝ) <
      (3*Real.sqrt ((2471052059/2500000000)^2+(4+2839/25000)^2+
        (1-10000000/33257403)^2)/8-1)^2 := by
  have hd : (4288/1000 : ℝ) <
      Real.sqrt ((2471052059/2500000000)^2+(4+2839/25000)^2+
        (1-10000000/33257403)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hr : (608/1000 : ℝ) <
      3*Real.sqrt ((2471052059/2500000000)^2+(4+2839/25000)^2+
        (1-10000000/33257403)^2)/8-1 := by
    linarith
  have hsquare : (608/1000 : ℝ)^2 <
      (3*Real.sqrt ((2471052059/2500000000)^2+(4+2839/25000)^2+
        (1-10000000/33257403)^2)/8-1)^2 := by
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).2 hr
  have hgap : (10134347105962947004384505025271729/27651371357610225000000000000000000 : ℝ)
      < (608/1000)^2 := by norm_num
  exact hgap.trans hsquare

/-- A connected body whose continuous height coordinate attains two values
also attains every intermediate height. -/
theorem connected_body_contains_intermediate_height
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsConnected body) (height : X → ℝ)
    (hheight : ContinuousOn height body) (lo hi target : ℝ)
    (hlo : ∃ x ∈ body, height x = lo)
    (hhi : ∃ x ∈ body, height x = hi)
    (htargetLo : lo ≤ target) (htargetHi : target ≤ hi) :
    ∃ x ∈ body, height x = target := by
  have hlevels : IsConnected (height '' body) := hbody.image height hheight
  have hlo' : lo ∈ height '' body := by
    rcases hlo with ⟨x,hx,hxHeight⟩
    exact ⟨x,hx,hxHeight⟩
  have hhi' : hi ∈ height '' body := by
    rcases hhi with ⟨x,hx,hxHeight⟩
    exact ⟨x,hx,hxHeight⟩
  have htarget : target ∈ Set.Icc lo hi := ⟨htargetLo,htargetHi⟩
  rcases hlevels.Icc_subset hlo' hhi' htarget with ⟨x,hx,hxHeight⟩
  exact ⟨x,hx,hxHeight⟩

/-- Each of the four contact-chord midpoint heights is crossed by any
connected body containing the contacts at heights one and five. -/
theorem connected_body_meets_contact_midpoint_heights
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsConnected body) (height : X → ℝ)
    (hheight : ContinuousOn height body)
    (hLow : ∃ x ∈ body, height x = 1)
    (hHigh : ∃ x ∈ body, height x = 5)
    (alpha beta : ℝ)
    (hAlphaLo : 0 ≤ alpha) (hAlphaHi : alpha ≤ 1)
    (hBetaLo : 0 ≤ beta) (hBetaHi : beta ≤ 1) :
    (∃ x ∈ body, height x = 3) ∧
    (∃ x ∈ body, height x = 3+beta/2) ∧
    (∃ x ∈ body, height x = 3-alpha/2) ∧
    (∃ x ∈ body, height x = 3+(beta-alpha)/2) := by
  have hslice (target : ℝ) (hlo : 1 ≤ target) (hhi : target ≤ 5) :
      ∃ x ∈ body, height x = target :=
    connected_body_contains_intermediate_height hbody height hheight 1 5 target
      hLow hHigh hlo hhi
  refine ⟨hslice 3 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · exact hslice (3+beta/2) (by linarith [hBetaLo]) (by linarith [hBetaHi])
  · exact hslice (3-alpha/2) (by linarith [hAlphaHi]) (by linarith [hAlphaLo])
  · exact hslice (3+(beta-alpha)/2)
      (by linarith [hBetaLo,hAlphaHi]) (by linarith [hBetaHi,hAlphaLo])

/-- The C++ disk integrator's expanded margin is exactly the squared radius
of the chord-ball section minus squared distance to its projected midpoint. -/
theorem bridge_chord_disk_margin_identity
    (x z cx cz dx dz y h D : ℝ)
    (hD : D^2 = y^2 + dx^2 + dz^2) :
    (3*D/8-1)^2-h^2-
        ((x-(cx+dx/2))^2+(z-(cz+dz/2))^2) =
      1+9*y^2/64-h^2-(x-cx)^2-(z-cz)^2
        +(x-cx)*dx+(z-cz)*dz-7*(dx^2+dz^2)/64-3*D/4 := by
  nlinarith [hD]

/-- Bounds enclosing the low-inclination angles and both homothetic
intersections with the forbidden ellipsoid. -/
theorem bridge_inclination_constants :
    (583/1000 : ℝ)^2+(203/250)^2 < 1 ∧
    4*(583/1000 : ℝ)-(203/250)*(283/200) > 9/8 ∧
    4*(583/1000 : ℝ)-283/200 > (203/250)*(9/8) ∧
    ((1+203/250 : ℝ)*(283/200))/(583/1000) < 22/5 ∧
    (3/14 : ℝ)^2 * (8+(9/4)^2*196/73) < 1 ∧
    (1/5 : ℝ)^2 * (8+(12/5)^2*196/73) < 1 := by
  norm_num

/-- Each wing's necessary displacement limits the other wing's allowance. -/
theorem bridge_shared_allowance (room ex ez rx rz reqx reqz : ℝ)
    (hx : 0 ≤ rx) (hz : 0 ≤ rz) (hroom : ex+ez ≤ room)
    (hreqx : reqx ≤ ex) (hreqz : reqz ≤ ez) :
    rx*ex ≤ rx*(room-reqz) ∧ rz*ez ≤ rz*(room-reqx) := by
  refine ⟨mul_le_mul_of_nonneg_left ?_ hx, mul_le_mul_of_nonneg_left ?_ hz⟩ <;>
    linarith

theorem low_bridge_below_record :
    (47/25 : ℚ) < 2075908025784/1099511627776 := by
  norm_num

/-- A lower bound on the separation of the marked coordinates improves
the farthest distance from their midpoint within the unit interval. -/
theorem bridge_midpoint_radius (a b x d : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hd : d ≤ b-a) (hx : 0 ≤ x ∧ x ≤ 1) :
    |x-(a+b)/2| ≤ 1-d/2 := by
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The two wall reaches at a yaw can be chosen simultaneously as soon
as the chord fraction lies strictly in its forbidden axial interval. -/
theorem chord_axial_yaw (D t : ℝ) (hD : 3 < D)
    (ht : 0 < t) (ht' : t < 1) (hfrac : 1 / (D+1) < t*(1-t)) :
    ∃ X Y : ℝ, 1 < X ∧ 1 < Y ∧ X^2+Y^2 = D^2-1 ∧
      1 < (1-t)*X ∧ 1 < t*Y := by
  have hu : 0 < 1-t := by linarith
  let z := t*(1-t)
  have hz : 0 < z := mul_pos ht hu
  let a := 1/(1-t)
  let b := 1/t
  have ha : 1 < a := (lt_div_iff₀ hu).2 (by linarith)
  have hb : 1 < b := (lt_div_iff₀ ht).2 (by linarith)
  have hfirst : 0 < (D+1)*z-1 := by
    have hh := (div_lt_iff₀ (show 0 < D+1 by linarith)).1 hfrac
    change 1 < z*(D+1) at hh
    linarith
  have hsecond : 0 < (D-1)*z+1 := by
    linarith [mul_pos (show 0 < D-1 by linarith) hz]
  have hfactor : 0 < (D^2-1)*z^2-(1-2*z) := by
    convert mul_pos hfirst hsecond using 1
    ring
  have hinv : (a^2+b^2)*z^2 = 1-2*z := by
    dsimp [a,b,z]
    field_simp [ht.ne',hu.ne']
    ring
  have hsum : a^2+b^2 < D^2-1 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hz 2)).1
    rw [hinv]
    linarith
  let h := (D^2-1-(a^2+b^2))/2
  have hh : 0 < h := by dsimp [h]; linarith
  let X := Real.sqrt (a^2+h)
  let Y := Real.sqrt (b^2+h)
  have hX : X^2 = a^2+h := Real.sq_sqrt (by positivity)
  have hY : Y^2 = b^2+h := Real.sq_sqrt (by positivity)
  have hx : a < X := (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).1 (by linarith)
  have hy : b < Y := (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).1 (by linarith)
  refine ⟨X,Y,ha.trans hx,hb.trans hy,?_,?_,?_⟩
  · dsimp [h] at hX hY
    linarith
  · simpa [mul_comm] using (div_lt_iff₀ hu).1 (show (1 : ℝ) / (1-t) < X from hx)
  · simpa [mul_comm] using (div_lt_iff₀ ht).1 (show (1 : ℝ) / t < Y from hy)

theorem chord_axial_interval (D t : ℝ) (hD : 3 < D)
    (h : |t-1/2| < Real.sqrt ((D-3)/(D+1))/2) :
    1/(D+1) < t*(1-t) := by
  have hnonneg : 0 ≤ (D-3)/(D+1) := div_nonneg (by linarith) (by linarith)
  have hsquare :
      |t-1/2|^2 < (Real.sqrt ((D-3)/(D+1))/2)^2 :=
    (sq_lt_sq₀ (abs_nonneg _) (by positivity)).2 h
  rw [sq_abs, div_pow, Real.sq_sqrt hnonneg] at hsquare
  have heq : (D-3)/(D+1) = 1-4*(1/(D+1)) := by
    field_simp [show D+1 ≠ 0 by linarith]
    ring
  have hclear := (lt_div_iff₀ (show 0 < (2 : ℝ)^2 by norm_num)).1 hsquare
  norm_num at hclear
  nlinarith only [hclear, heq]

/-- A weighted bound at the corner bounds the square shift at every station. -/
theorem chord_shift_budget (a b t l w e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (hwl : w ≤ l) (hwr : w ≤ 1-l) (ham : (1-l)*a+l*b ≤ e) :
    (1-t)*a+t*b ≤ max t (1-t)*(e/w) := by
  have hab : a+b ≤ e/w := by
    apply (le_div_iff₀ hw).2
    linarith [mul_le_mul_of_nonneg_right hwr ha, mul_le_mul_of_nonneg_right hwl hb]
  have hm : 0 ≤ max t (1-t) := by linarith [le_max_left t (1-t), le_max_right t (1-t)]
  calc
    (1-t)*a+t*b ≤ max t (1-t)*a+max t (1-t)*b :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right t (1-t)) ha)
        (mul_le_mul_of_nonneg_right (le_max_left t (1-t)) hb)
    _ = max t (1-t)*(a+b) := by ring
    _ ≤ max t (1-t)*(e/w) := mul_le_mul_of_nonneg_left hab hm

/-- The midpoint of two points in a unit interval has an offset budget
given by their signed separation. -/
theorem bridge_midpoint_deficit (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
    |x+y-1| ≤ 1-(y-x) := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The volume of a spherical cap, in units of `pi / 3`, is convex
in the cap height up to the equator. -/
theorem bridge_cap_convex (r x y t : ℝ)
    (hxr : x ≤ r) (hyr : y ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1-t)*x+t*y)^2*(3*r-((1-t)*x+t*y)) ≤
      (1-t)*(x^2*(3*r-x))+t*(y^2*(3*r-y)) := by
  have hfactor : 0 ≤ 3*r-((2-t)*x+(1+t)*y) := by
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hxr (show 0 ≤ 2-t by linarith))
      (mul_le_mul_of_nonneg_left hyr (show 0 ≤ 1+t by linarith))
    linarith
  have hnonneg := mul_nonneg
    (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (x-y))) hfactor
  apply sub_nonneg.mp
  convert hnonneg using 1
  ring

theorem midpoint_angle_constants :
    (5744/10000 : ℝ)^2+(1637/2000)^2 < 1 ∧
    4*(5744/10000 : ℝ)-(1637/2000)*(141422/100000) > 17/16 ∧
    4*(5744/10000 : ℝ)-141422/100000 > (1637/2000)*(17/16) ∧
    (5614/10000 : ℝ)^2+(331/400)^2 < 1 ∧
    4*(5614/10000 : ℝ)-(331/400)*(141422/100000) > 1+1/4096 ∧
    4*(5614/10000 : ℝ)-141422/100000 > (331/400)*(1+1/4096) ∧
    (1/8192 : ℝ) > 122/1000000 ∧
    16*((1/5 : ℝ)-(1/5)^3/3)-4/239 > 157/50 ∧
    (1637/2000 : ℝ)^2+(23/40)^2 > 1 ∧
    3*(40/23 : ℝ) > 8000/1637 ∧
    2*(40/23 : ℝ)+2 > 8000/1637 := by
  norm_num

/-- Core points at the two anchor heights confine the horizontal offset. -/
theorem crossing_offset_interval (b a r x y : ℝ)
    (hx : x ≤ r) (hy : -r ≤ y)
    (hp : 0 ≤ b-a+x) (hq : b+a+y ≤ 1) :
    |b-1/2| ≤ 1/2-a+r := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lower bounds for an affine family at the two endpoints are lower
bounds for their secant throughout the interval. -/
theorem crossing_secant_bound (s b x y l r t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : l ≤ s*x+b) (hr : r ≤ s*y+b) :
    (1-t)*l+t*r ≤ s*((1-t)*x+t*y)+b := by
  calc
    _ ≤ (1-t)*(s*x+b)+t*(s*y+b) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hr ht)
    _ = _ := by ring

theorem first_crossing_constants :
    (3999/1000 : ℝ)^2*(1-7776/10000) > 2*(1+7776/10000) ∧
    (69/80 : ℝ)^2 < 3/4 ∧
    (3999/1000 : ℝ)/2-141422/100000 > (3/5)*(69/80) ∧
    (3999/1000 : ℝ)^2+(3/5)^2 > 16 ∧
    (69/80 : ℝ)^2+(100/237)^2 < 1 ∧
    (56/65 : ℝ) < 69/80 ∧
    2*(100/237 : ℝ)^2 < 1 := by
  norm_num

theorem deep_crossing_constants :
    (3999/1000 : ℝ)+1-19/100 = 4809/1000 ∧
    (3/4 : ℝ)+9/10 = 33/20 ∧
    (1 : ℝ)+27/20 = 47/20 ∧
    (27/20 : ℝ)-(33/20)/2 = 21/40 ∧
    (4809/1000 : ℝ)^2+(33/20)^2 > (127/25)^2 ∧
    (21/40 : ℝ)^2+2*(1/2)^2 < (9/10)^2 ∧
    (3/8 : ℝ)*(127/25)-1 > 9/10 ∧
    (17/40 : ℝ)^2*18 < (1+161/200)^2 ∧
    (5999/2000 : ℝ)-161/200 > 219/100 ∧
    (866025/1000000 : ℝ)^2 < 3/4 ∧
    (866026/1000000 : ℝ)^2 > 3/4 ∧
    (100/237 : ℝ)^2 < 1/4 := by
  norm_num

/-- A ray whose last point has vertical displacement at least 3.9 loses
the whole interval more than 9/8 away from either endpoint. -/
theorem end_band_axial_fraction (d D : ℝ) (hd : 39/10 ≤ d) (hle : d ≤ D) :
    0 < (9/8)/d ∧ (9/8)/d < 1/2 ∧
      1/(D+1) < ((9/8)/d)*(1-(9/8)/d) := by
  have hdpos : 0 < d := by linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 8*d+111/5 by linarith)
  have hpoly : d^2 < (9/8)*(d-9/8)*(d+1) := by nlinarith only [hprod]
  have hfirst := one_div_le_one_div_of_le (show 0 < d+1 by linarith)
    (show d+1 ≤ D+1 by linarith)
  have hquot : 1/(d+1) < ((9/8)*(d-9/8))/d^2 := by
    apply (div_lt_div_iff₀ (by linarith) (pow_pos hdpos 2)).2
    simpa only [one_mul] using hpoly
  refine ⟨by positivity, (div_lt_iff₀ hdpos).2 (by linarith), ?_⟩
  calc
    1/(D+1) ≤ 1/(d+1) := hfirst
    _ < ((9/8)*(d-9/8))/d^2 := hquot
    _ = ((9/8)/d)*(1-(9/8)/d) := by field_simp

/-- The cube difference is the weighted ray volume, up to a common factor.
The blocked interval accounts for half the volume of the flagged end. -/
theorem end_band_cubic_loss (r c L : ℝ) (hr : 0 ≤ r) (hc : 39/10 ≤ c)
    (hcut : r ≤ c-9/8) (hL : c ≤ L) :
    (L-9/8)^3-r^3 ≥ (L^3-c^3)/2 := by
  have hlower : 0 ≤ (71/100 : ℝ)*L := by linarith
  have hclower : 0 ≤ (71/100 : ℝ)*c := by linarith
  have hl : (71/100 : ℝ)*L ≤ L-9/8 := by linarith
  have hcc : (71/100 : ℝ)*c ≤ c-9/8 := by linarith
  have hsqL := (sq_le_sq₀ hlower (hlower.trans hl)).2 hl
  have hsqc := (sq_le_sq₀ hclower (hclower.trans hcc)).2 hcc
  have hmul := mul_le_mul hl hcc hclower (hlower.trans hl)
  have hsum : (L^2+L*c+c^2)/2 ≤ (L-9/8)^2+(L-9/8)*(c-9/8)+(c-9/8)^2 := by
    nlinarith only [hsqL, hsqc, hmul, sq_nonneg L, sq_nonneg c,
      mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ c by linarith)]
  have hfactor := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hL)
  have hcutCube := pow_le_pow_left₀ hr hcut 3
  nlinarith only [hfactor, hcutCube]

theorem end_band_height_constants :
    (4999/1000 : ℝ)-17/16 > 39/10 ∧
    (79/16 : ℝ)-1 > 39/10 ∧
    (17/16+9/8 : ℝ) = 35/16 ∧
    (79/16-9/8 : ℝ) = 61/16 ∧
    (4/5+9/8 : ℝ) < 2 ∧
    (17/40 : ℝ)^2*18 < (1+161/200)^2 ∧
    (35/16 : ℝ) < 5999/2000-161/200 ∧
    (3 : ℝ)+161/200 < 61/16 ∧
    (2/7 : ℝ)*(4999/1000) > 17/16 ∧
    (2/7 : ℝ)*5+(5/7)*(17/16) = 35/16 ∧
    (2/7 : ℝ)*5+(5/7)*(4/5) = 2 ∧
    (5/7 : ℝ)*(1-5/7) > 1/(4999/1000-17/16+1) ∧
    (69/80 : ℝ)^2 + (50/117)^2 < 1 ∧
    (83/100 : ℝ)^2 + (125/236)^2 < 1 := by
  norm_num

/-- The two shifted end bands stay away from the ellipsoid when the upper
anchor is the actual top, which may be higher than the upper corner entry. -/
theorem end_band_varying_top (e : ℝ) (he : 3999/1000 ≤ e) :
    3/16 < e/2-(17/40)*Real.sqrt (e^2+2) := by
  let a : ℝ := 3999/1000
  have ha : 0 ≤ a := by norm_num [a]
  have hae : a ≤ e := he
  have hroot (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x^2+2) := by
    apply (sq_le_sq₀ hx (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hpos : 0 < Real.sqrt (e^2+2)+Real.sqrt (a^2+2) := by positivity
  have hs : Real.sqrt (e^2+2)-Real.sqrt (a^2+2) ≤ e-a := by
    apply (mul_le_mul_iff_right₀ hpos).1
    have hcomp := mul_le_mul_of_nonneg_left (add_le_add (hroot e (ha.trans hae)) (hroot a ha))
      (sub_nonneg.mpr hae)
    nlinarith only [Real.sq_sqrt (show 0 ≤ e^2+2 by positivity),
      Real.sq_sqrt (show 0 ≤ a^2+2 by positivity), hcomp]
  have hbase : (17/40)*Real.sqrt (a^2+2) < a/2-3/16 := by
    have hroot_limit : Real.sqrt (a^2+2) < (a/2-3/16)/(17/40) := by
      apply (Real.sqrt_lt (by positivity) (by norm_num [a])).2
      norm_num [a]
    simpa only [mul_comm] using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 17/40)).1 hroot_limit
  have finish (x y b c : ℝ) (h₁ : x-y ≤ b-c)
      (h₂ : (17/40)*y < c/2-3/16) (h₃ : c ≤ b) :
      (3/16 : ℝ) < b/2-(17/40)*x := by linarith
  exact finish _ _ e a hs hbase hae

/-- The projected reach required by one strict wall inequality. -/
theorem chord_disk_reach_threshold (c r : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    let d := c^2+r^2
    let p := (c+r*Real.sqrt (d-1))/d
    0 < p ∧ p < 1 ∧ c*p-r*Real.sqrt (1-p^2) = 1 := by
  let d := c^2+r^2
  let v := Real.sqrt (d-1)
  let p := (c+r*v)/d
  let q := (c*v-r)/d
  change 0 < p ∧ p < 1 ∧ c*p-r*Real.sqrt (1-p^2) = 1
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hc2 : 1 < c^2 := by simpa using (sq_lt_sq₀ zero_le_one hc0.le).2 hc
  have hd : 1 < d := by dsimp [d]; linarith [sq_nonneg r]
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = d-1 := Real.sq_sqrt (sub_nonneg.mpr hd.le)
  have hcv2 : r^2 < (c*v)^2 := calc
    r^2 < r^2+(c^2-1)*d := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hc2) hd0)
    _ = (c*v)^2 := by rw [mul_pow, hv2]; dsimp [d]; ring
  have hcv : r < c*v := (sq_lt_sq₀ hr (mul_nonneg hc0.le hv)).1 hcv2
  have hp : 0 < p := div_pos (add_pos_of_pos_of_nonneg hc0 (mul_nonneg hr hv)) hd0
  have hq : 0 < q := div_pos (sub_pos.mpr hcv) hd0
  have hnorm : p^2+q^2 = 1 := by
    have hnum : (c+r*v)^2+(c*v-r)^2 = d^2 := calc
      _ = d*(1+v^2) := by dsimp [d]; ring
      _ = _ := by rw [hv2]; ring
    simp only [p, q, div_pow, ← add_div, hnum, div_self (pow_ne_zero 2 hd0.ne')]
  have hp2 : p^2 < 1 := by linarith [pow_pos hq 2]
  have hp1 : p < 1 := (sq_lt_sq₀ hp.le zero_le_one).1 (by simpa using hp2)
  have hroot : Real.sqrt (1-p^2) = q := by
    rw [show 1-p^2 = q^2 by linarith, Real.sqrt_sq hq.le]
  refine ⟨hp, hp1, ?_⟩
  rw [hroot]
  dsimp [p, q]
  field_simp [hd0.ne']
  dsimp [d]
  ring

theorem chord_disk_reach_increases (c r p q : ℝ)
    (hc : 0 < c) (hr : 0 ≤ r) (hp : 0 ≤ p) (h : p < q) :
    c*p-r*Real.sqrt (1-p^2) < c*q-r*Real.sqrt (1-q^2) := by
  have hs := (sq_lt_sq₀ hp (hp.trans h.le)).2 h
  have hroot := Real.sqrt_le_sqrt (show 1-q^2 ≤ 1-p^2 by linarith)
  have hmul := mul_lt_mul_of_pos_left h hc
  linarith [mul_le_mul_of_nonneg_left hroot hr]

/-- Both projected reaches can exceed their thresholds within the same budget. -/
theorem chord_disk_reach_budget (a b total : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2+b^2 < total ↔ ∃ p q : ℝ, a < p ∧ b < q ∧ p^2+q^2 = total := by
  constructor
  · intro h
    let surplus := (total-a^2-b^2)/2
    have hs : 0 < surplus := by dsimp [surplus]; linarith
    have ha' : 0 ≤ a^2+surplus := by positivity
    have hb' : 0 ≤ b^2+surplus := by positivity
    refine ⟨Real.sqrt (a^2+surplus), Real.sqrt (b^2+surplus), ?_, ?_, ?_⟩
    · exact (Real.lt_sqrt ha).2 (by linarith)
    · exact (Real.lt_sqrt hb).2 (by linarith)
    · rw [Real.sq_sqrt ha', Real.sq_sqrt hb']
      dsimp [surplus]
      ring
  · rintro ⟨p, q, hp, hq, htotal⟩
    have hp2 := (sq_lt_sq₀ ha (ha.trans hp.le)).2 hp
    have hq2 := (sq_lt_sq₀ hb (hb.trans hq.le)).2 hq
    linarith

theorem chord_disk_paired_derivative (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u)
    (hsum : u+v ≤ 1) : v^3*(1-v) ≤ u^3*(1-u) := by
  have hs := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hsum)
  have hprod : v*(1-v) ≤ u*(1-u) := by nlinarith only [hs]
  have hsq := (sq_le_sq₀ hv (hv.trans huv)).2 huv
  have hright : 0 ≤ u*(1-u) := mul_nonneg (hv.trans huv) (by linarith)
  have hleft : 0 ≤ v*(1-v) := mul_nonneg hv (by linarith)
  calc
    v^3*(1-v) = v^2*(v*(1-v)) := by ring
    _ ≤ u^2*(u*(1-u)) := mul_le_mul hsq hprod hleft (sq_nonneg u)
    _ = u^3*(1-u) := by ring

/-- The static bridge example has core volume above the 117/50 trial. -/
theorem bridge_without_height_anchor_volume (c : ℝ) (h₀ : 7/5 ≤ c) (h₁ : c ≤ 14143/10000) :
    (117/50 : ℝ) < 8-4*c-2*c/10000-2*(c-7/5)^2 := by
  have hl : 0 ≤ c-7/5 := sub_nonneg.mpr h₀
  have hu : c-7/5 ≤ 143/10000 := by linarith
  have hsq := (sq_le_sq₀ hl (by norm_num : (0 : ℝ) ≤ 143/10000)).2 hu
  linarith

theorem chord_profile_height_margins :
    (2 : ℝ) < ((3999/1000)*(9/25))^2 ∧
    (219/100 : ℝ) < 5999/2000-809/1000 ∧
    (3 : ℝ)+809/1000 < 61/16 ∧
    (4/5 : ℝ) < 809/1000 := by
  norm_num

theorem second_wing_translation_constants :
    (251/50 : ℝ)^2 < (4809/1000)^2+(29/20)^2 ∧
    (21/40 : ℝ)^2+2*(1/2)^2 < ((3/8)*(251/50)-1)^2 := by
  norm_num

theorem sixty_yaw_grid_tightening_constants :
    (1/2 : ℝ) < 4761/4917 ∧ (9919/10081 : ℝ)^2 < 4761/4917 := by
  norm_num

theorem crossing_height_chord_ellipsoid_bound (n q a r d : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < d)
    (h : (n-r^2)*a^2*d ≤ (a^2-r^2)*q) :
    n/r^2-(a^2-r^2)*q/(a^2*r^2*d) ≤ 1 := by
  have hd' : 0 < a^2*r^2*d := by positivity
  apply (mul_le_mul_iff_right₀ hd').mp
  calc
    _ = n*a^2*d-(a^2-r^2)*q := by
      field_simp [ne_of_gt ha, ne_of_gt hr, ne_of_gt hd]
    _ ≤ r^2*a^2*d := by nlinarith only [h]
    _ = _ := by ring

theorem crossing_height_chord_model_constants :
    (493/565 : ℝ)^2+(276/565)^2=1 ∧
    (187/205 : ℝ)^2+(84/205)^2=1 ∧
    (10/23 : ℝ)^2<1-(493/565+1/1000)^2 ∧
    (9088/9137 : ℝ)^2+(945/9137)^2=1 ∧
    (10/23 : ℝ)^2<1-(876/1000)^2 := by
  norm_num

theorem longer_chord_ellipsoid_constants :
    (951/1000 : ℝ) < 1-(10/49)^2 ∧
    (3/16 : ℝ)+1000/3999 < 1/4+10/49 ∧
    (1/8 : ℝ)+1000/3999 < 19/100+10/49 := by
  norm_num

theorem bottom_chord_height_margin :
    (876/1000 : ℝ)^2+(482/1000)^2<1 ∧
    2<(1415/1000 : ℝ)^2 ∧
    (49/10 : ℝ)^2<(4799/1000)^2+((482/1000*(4799/1000)-1415/1000)/(876/1000))^2 := by
  norm_num

theorem marked_diameter_full_slab_margin (h z : ℝ)
    (hh : h ≤ 4) (hz : z^2 ≤ 1) :
    2*h^2+z^2 < (h-1)^2+(h+9/10)^2 := by
  nlinarith only [hh,hz]

theorem marked_diameter_full_slab_split_constants :
    (5/2 : ℝ)^2<15/2 ∧ 2<(3/2 : ℝ)^2 ∧
    (15/2 : ℝ)<(11/4)^2 ∧ 13<(39/10 : ℝ)^2 := by
  norm_num

theorem marked_diameter_common_corner_constants :
    (3823/1000 : ℝ)^2<117/8 ∧
    2*(177/1000 : ℝ)<(596/1000)^2 ∧
    (34/100 : ℝ)<((1414/1000)-(177/1000)/(1414/1000)-596/1000)/2 ∧
    (26/100 : ℝ)<(2-2*(177/1000)-596/1000)/4 ∧
    (2+596/1000 : ℝ)/(3823/1000)<74/100 ∧
    (177/1000 : ℝ)/(1414/1000)<2*(34/100)*(26/100)*(74/100) ∧
    2*(13/25 : ℝ)^2<(92/125)^2 := by
  norm_num

theorem paired_chord_normal_constants :
    (339/100 : ℝ)^2<((49/10)^2-1)/2 ∧
    (19/20 : ℝ)^2<1-2/(49/10)^2 ∧
    (87/100 : ℝ)^2<1-(12/25)^2 ∧
    1-(12/25 : ℝ)^2<(439/500)^2 ∧
    (10/49 : ℝ)*(12/25)<87/100 ∧
    (12/25 : ℝ)+(10/49)*(439/500)<(19/20)*(339/200-1) ∧
    (200/2401 : ℝ)-(2201/2401)*(21/29)< -(337/625) := by
  norm_num

theorem full_diameter_yaw_arc_constants :
    (2415/1000 : ℝ)^2<240/41 ∧
    (2415/1000 : ℝ)^2<6000/841 ∧
    (2415/1000 : ℝ)^2<9204/1300 ∧
    2*(1+(21/20 : ℝ)^2)<(2051/1000)^2 ∧
    (2051/1000 : ℝ)+21/20+20/21<4054/1000 ∧
    (89/100 : ℝ)<20/21-55/1000 ∧
    (11/100 : ℝ)*6<(89/100)^2 ∧
    (777/1000 : ℝ)<((3999/1000)^2-2)/((3999/1000)^2+2) ∧
    1-(777/1000 : ℝ)^2<(631/1000)^2 ∧
    1+(1415/1000 : ℝ)/(777/1000)<(3/4)*(3999/1000) ∧
    1+(1415/1000+631/1000 : ℝ)/(777/1000)<(3/4)*(4999/1000) := by
  norm_num

theorem anchored_crossing_row (a b k u v u₀ v₀ y h s : ℝ)
    (hu : a*u₀=|a|/2) (hv : b*v₀=|b|/2) :
    let R := 1/2-h*k+(|a|+|b|)/2
    1/2+s*R+k*(y-1-h)+a*u+b*v =
      k*(y-1)+a*(u-u₀)+b*(v-v₀)+(1+s)*R := by
  dsimp only
  simp only [mul_sub,hu,hv]
  ring

theorem crossing_row_difference (a b k u v y u' v' y' offset : ℝ) :
    (offset+a*u+b*v+k*y)-(offset+a*u'+b*v'+k*y') =
      a*(u-u')+b*(v-v')+k*(y-y') := by ring

theorem common_diameter_arc_normal_constants :
    4*(2398/1000 : ℝ)^2<(49/10)^2-1 ∧
    4*(2704/1000 : ℝ)^2<(11/2)^2-1 ∧
    1+(4/5 : ℝ)^2<(1281/1000)^2 ∧
    (637/1000 : ℝ)<(2398/1000)*(4/5)-1281/1000 ∧
    (882/1000 : ℝ)<(2704/1000)*(4/5)-1281/1000 ∧
    (99/100 : ℝ)^2<1-2*(52/100)^2/(11/2)^2 ∧
    (17/100 : ℝ)<(637/1000)*(19/20)/(1415/1000)-25/98 ∧
    (19/50 : ℝ)<(882/1000)*(99/100)/(1415/1000)-5/22 := by
  norm_num

theorem two_mark_test_body_constants :
    (141/100 : ℝ)^2 < 2 ∧ (2 : ℝ)^2/5 < (9/10)^2 ∧
    15 < (3873/1000 : ℝ)^2 ∧ (1414/1000 : ℝ)^2 < 2 ∧
    (4123/1000 : ℝ)^2 < 17 ∧
    2*(3873/1000-2*(1414/1000) : ℝ)/(4123/1000)<51/100 ∧
    (2*(141/100)-1/36-(141/100-1)^2-2*(141/100-11/10)*(51/100)^2-(51/100)^3 : ℝ)
      =20971883/9000000 ∧
    (233/100 : ℝ)<20971883/9000000 ∧
    ((139/50)^2+2*(4/5)^2 : ℝ)=22521/2500 ∧ (9 : ℝ)<22521/2500 ∧
    (1/5 : ℝ)*((21/50)*(1/5-11/100)-((1/5)^2-(11/100)^2))=99/50000 ∧
    (20971883/9000000-99/50000 : ℝ)=20954063/9000000 ∧
    (20954063/9000000 : ℝ)<233/100 := by
  norm_num

theorem chord_convex_hull_deficit_at_four :
    min (1 : ℝ) (3/(2*(4-3)))*(1-3/4)^3=1/64 := by
  norm_num [min_def]

end OrourkeSofa
