import ConnectedCore
import Stress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Continuity

namespace OrourkeSofa

/-- The two marked bridge endpoints for the fixed five-point pose with
`D = 32/7` and transverse scale `d = sqrt 30 / 16`. -/
noncomputable def mergedBridgeLowerEndpoint : K4Point :=
  (-((Real.sqrt 30 / 16) * (32 / 7 - 1)), (1, 1 - Real.sqrt 30 / 16))

noncomputable def mergedBridgeUpperEndpoint : K4Point :=
  (Real.sqrt 30 / 16, (5, 1 + (Real.sqrt 30 / 16) * (32 / 7 - 1)))

noncomputable def mergedBridgeMiddleEndpoint : K4Point :=
  (1, (33 / 8, 9 * Real.sqrt 30 / 56))

noncomputable def mergedBridgeTranslate (ox oy oz : ℝ) (point : K4Point) : K4Point :=
  (ox + point.1, (oy + point.2.1, oz + point.2.2))

noncomputable def mergedBridgeRelative (ox oy oz : ℝ) (point : K4Point) : K4Point :=
  (point.1 - ox, (point.2.1 - oy, point.2.2 - oz))

noncomputable def mergedBridgeTranslatedMaterialToWorld
    (ox oy oz station h g : ℝ) : K4Point :=
  mergedBridgeTranslate ox oy oz (Stress.mergedBridgeMaterialToWorld station h g)

/-- The symmetric bridge family with longitudinal axis `(d,k,d)`. -/
noncomputable def symmetricBridgeMaterialToWorld
    (d k D station h g : ℝ) : K4Point :=
  (-d * (D - 1) + d * station + Real.sqrt 2 * h / 2 + 1 / 2
      - k * Real.sqrt 2 * g / 2,
    (1 + k * station + Real.sqrt 2 * d * g,
      1 - d + d * station - Real.sqrt 2 * h / 2 - 1 / 2
        - k * Real.sqrt 2 * g / 2))

noncomputable def symmetricBridgeTubeGauge
    (d k D : ℝ) (point : K4Point) : ℝ :=
  |point.1 - point.2.2 + d * (D - 2)|
    + |-k * (point.1 + point.2.2 + d * D - 1)
        + 2 * d * (point.2.1 - 1)|

def symmetricBridgeThresholdPolynomial (k : ℝ) : ℝ :=
  2 * k^3 - 18 * k^2 + 49 * k - 31

/-- Exact tube gauge identity for the symmetric family. The orthogonality
condition is `k^2+2*d^2=1`; no particular translation is built into it. -/
theorem symmetric_bridge_tube_gauge_identity
    (d k D station h g : ℝ) (hunit : k^2 + 2 * d^2 = 1) :
    symmetricBridgeTubeGauge d k D
      (symmetricBridgeMaterialToWorld d k D station h g)
      = Real.sqrt 2 * (|h| + |g|) := by
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hH :
      (symmetricBridgeMaterialToWorld d k D station h g).1
        - (symmetricBridgeMaterialToWorld d k D station h g).2.2 + d * (D - 2)
        = Real.sqrt 2 * h := by
    dsimp [symmetricBridgeMaterialToWorld]
    ring
  have hG :
      -k * ((symmetricBridgeMaterialToWorld d k D station h g).1
        + (symmetricBridgeMaterialToWorld d k D station h g).2.2 + d * D - 1)
        + 2 * d * ((symmetricBridgeMaterialToWorld d k D station h g).2.1 - 1)
        = Real.sqrt 2 * g := by
    dsimp [symmetricBridgeMaterialToWorld]
    calc
      _ = Real.sqrt 2 * (k^2 + 2 * d^2) * g := by ring
      _ = Real.sqrt 2 * g := by rw [hunit]; ring
  unfold symmetricBridgeTubeGauge
  rw [hH, hG]
  simp only [abs_mul, abs_of_pos hspos]
  ring

theorem symmetric_bridge_material_square_in_tube
    (d k D station h g : ℝ) (hunit : k^2 + 2 * d^2 = 1)
    (hsquare : |h| + |g| ≤ 1 / Real.sqrt 2) :
    symmetricBridgeTubeGauge d k D
      (symmetricBridgeMaterialToWorld d k D station h g) ≤ 1 := by
  rw [symmetric_bridge_tube_gauge_identity d k D station h g hunit]
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc
    Real.sqrt 2 * (|h| + |g|) ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hsquare (Real.sqrt_nonneg _)
    _ = 1 := by field_simp [ne_of_gt hspos]

/-- A symmetric bridge pose with `7/9≤k≤9/10`, unit direction, and height
gap four has no entrance-tube point on its lower core wall, even when the
third coordinate relative to the tube is negative. -/
theorem symmetric_bridge_hinge_gauge_exceeds_one_any_z
    (x y z d k D : ℝ) (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hd0 : 0 ≤ d)
    (hklo : 7 / 9 ≤ k) (hkhi : k ≤ 9 / 10)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4) :
    1 < symmetricBridgeTubeGauge d k D (x, (y, z)) := by
  let u : ℝ := x - z + d * (D - 2)
  let v : ℝ := -k * (x + z + d * D - 1) + 2 * d * (y - 1)
  have hk0 : 0 ≤ k := by linarith [hklo]
  have hk1 : k ≤ 1 := by linarith [hkhi]
  have hthreshold := Stress.symmetric_bridge_hinge_threshold
    d k D hd0 hklo hkhi hunit hheight
  have hmore : 0 ≤ 2 * k * x + 2 * d * (1 - y) := by
    positivity
  have hvalue : 1 < k * (2 * d * (D - 1) - 1)
      + 2 * k * x + 2 * d * (1 - y) := by
    linarith [hthreshold, hmore]
  have hcombine : k * u - v =
      k * (2 * d * (D - 1) - 1) + 2 * k * x + 2 * d * (1 - y) := by
    dsimp [u, v]
    ring
  have hpos : 0 < k * u - v := by rw [hcombine]; linarith
  have habs : |k * u - v| ≤ |u| + |v| := by
    calc
      |k * u - v| = |k * u + (-v)| := by congr 1
      _ ≤ |k * u| + |-v| := abs_add_le _ _
      _ = k * |u| + |v| := by rw [abs_mul, abs_of_nonneg hk0, abs_neg]
      _ ≤ |u| + |v| := by
        have hmul := mul_le_mul_of_nonneg_right hk1 (abs_nonneg u)
        nlinarith
  have hGauge : symmetricBridgeTubeGauge d k D (x, (y, z)) =
      |u| + |v| := by
    simp [symmetricBridgeTubeGauge, u, v]
  rw [hGauge]
  change 1 < |u| + |v|
  calc
    1 < k * (2 * d * (D - 1) - 1) + 2 * k * x + 2 * d * (1 - y) := hvalue
    _ = k * u - v := hcombine.symm
    _ = |k * u - v| := (abs_of_pos hpos).symm
    _ ≤ |u| + |v| := habs

/-- For a unit symmetric axis and height gap four, the lower-hinge cap is
equivalent to the sign of a cubic in the pitch parameter. -/
theorem symmetric_bridge_hinge_cap_iff_cubic_negative
    (d k D : ℝ) (hd0 : 0 ≤ d) (hklo : 7 / 9 ≤ k) (hklt : k < 1)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4) :
    (1 < k * (2 * d * (D - 1) - 1)) ↔
      symmetricBridgeThresholdPolynomial k < 0 := by
  have hkpos : 0 < k := by linarith [hklo]
  have hfour : 0 < 4 - k := by linarith [hklt]
  have hA0 : 0 ≤ 2 * d * (4 - k) :=
    mul_nonneg (mul_nonneg (by norm_num) hd0) hfour.le
  have hB0 : 0 ≤ 1 + k := by linarith
  have hvalue : k * (2 * d * (D - 1) - 1) = 2 * d * (4 - k) - k := by
    calc
      k * (2 * d * (D - 1) - 1) = 2 * d * (k * D - k) - k := by ring
      _ = 2 * d * (4 - k) - k := by rw [hheight]
  have hdSq : 2 * d^2 = 1 - k^2 := by nlinarith [hunit]
  have hsquare : (2 * d * (4 - k))^2 = 2 * (1 - k^2) * (4 - k)^2 := by
    calc
      (2 * d * (4 - k))^2 = 2 * (2 * d^2) * (4 - k)^2 := by ring
      _ = 2 * (1 - k^2) * (4 - k)^2 := by rw [hdSq]
  have hfactor : (2 * d * (4 - k))^2 - (1 + k)^2 =
      (1 + k) * (-(symmetricBridgeThresholdPolynomial k)) := by
    rw [hsquare]
    dsimp [symmetricBridgeThresholdPolynomial]
    ring
  have hsquareIff : (1 + k < 2 * d * (4 - k)) ↔
      (1 + k)^2 < (2 * d * (4 - k))^2 := by
    constructor
    · exact (sq_lt_sq₀ hB0 hA0).2
    · exact (sq_lt_sq₀ hB0 hA0).1
  have hpolyIff : ((1 + k)^2 < (2 * d * (4 - k))^2) ↔
      symmetricBridgeThresholdPolynomial k < 0 := by
    constructor
    · intro hsq
      have hdiff : 0 < (1 + k) * (-(symmetricBridgeThresholdPolynomial k)) := by
        rw [← hfactor]
        nlinarith [hsq]
      by_contra hnot
      have hpolyNonneg : 0 ≤ symmetricBridgeThresholdPolynomial k := le_of_not_gt hnot
      have hnegNonpos : -(symmetricBridgeThresholdPolynomial k) ≤ 0 := by linarith
      have hprod := mul_nonpos_of_nonneg_of_nonpos hB0 hnegNonpos
      linarith
    · intro hpoly
      have hneg : 0 < -(symmetricBridgeThresholdPolynomial k) := by linarith
      have hprod := mul_pos (by linarith : 0 < 1 + k) hneg
      rw [← hfactor] at hprod
      exact sub_pos.mp hprod
  have hlinearIff : (1 < 2 * d * (4 - k) - k) ↔
      (1 + k < 2 * d * (4 - k)) := by
    constructor <;> intro h <;> linarith
  rw [hvalue, hlinearIff, hsquareIff, hpolyIff]

theorem symmetric_bridge_hinge_margin_lt_one_of_cubic_positive
    (d k D : ℝ) (hd0 : 0 ≤ d) (hklo : 7 / 9 ≤ k) (hklt : k < 1)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4)
    (hpoly : 0 < symmetricBridgeThresholdPolynomial k) :
    k * (2 * d * (D - 1) - 1) < 1 := by
  have hkpos : 0 < k := by linarith [hklo]
  have hfour : 0 < 4 - k := by linarith [hklt]
  have hA0 : 0 ≤ 2 * d * (4 - k) :=
    mul_nonneg (mul_nonneg (by norm_num) hd0) hfour.le
  have hB0 : 0 ≤ 1 + k := by linarith
  have hvalue : k * (2 * d * (D - 1) - 1) = 2 * d * (4 - k) - k := by
    calc
      k * (2 * d * (D - 1) - 1) = 2 * d * (k * D - k) - k := by ring
      _ = 2 * d * (4 - k) - k := by rw [hheight]
  have hdSq : 2 * d^2 = 1 - k^2 := by nlinarith [hunit]
  have hsquare : (2 * d * (4 - k))^2 = 2 * (1 - k^2) * (4 - k)^2 := by
    calc
      (2 * d * (4 - k))^2 = 2 * (2 * d^2) * (4 - k)^2 := by ring
      _ = 2 * (1 - k^2) * (4 - k)^2 := by rw [hdSq]
  have hfactor : (2 * d * (4 - k))^2 - (1 + k)^2 =
      (1 + k) * (-(symmetricBridgeThresholdPolynomial k)) := by
    rw [hsquare]
    dsimp [symmetricBridgeThresholdPolynomial]
    ring
  have hprod : (2 * d * (4 - k))^2 < (1 + k)^2 := by
    have hneg : -(symmetricBridgeThresholdPolynomial k) < 0 := by linarith
    have hmul := mul_neg_of_pos_of_neg (by linarith : 0 < 1 + k) hneg
    rw [← hfactor] at hmul
    linarith
  have hAB : 2 * d * (4 - k) < 1 + k :=
    (sq_lt_sq₀ hA0 hB0).1 hprod
  rw [hvalue]
  linarith

/-- If the cubic is negative, the symmetric lower-hinge gauge exceeds one
throughout the whole lower overlap, with no sign assumption on `z`. -/
theorem symmetric_bridge_hinge_gauge_exceeds_one_for_cubic_negative
    (x y z d k D : ℝ) (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hd0 : 0 ≤ d)
    (hklo : 7 / 9 ≤ k) (hklt : k < 1)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4)
    (hpoly : symmetricBridgeThresholdPolynomial k < 0) :
    1 < symmetricBridgeTubeGauge d k D (x, (y, z)) := by
  let u : ℝ := x - z + d * (D - 2)
  let v : ℝ := -k * (x + z + d * D - 1) + 2 * d * (y - 1)
  have hk0 : 0 ≤ k := by linarith [hklo]
  have hk1 : k ≤ 1 := le_of_lt hklt
  have hthreshold := symmetric_bridge_hinge_cap_iff_cubic_negative
    d k D hd0 hklo hklt hunit hheight
  have hmargin : 1 < k * (2 * d * (D - 1) - 1) := hthreshold.mpr hpoly
  have hmore : 0 ≤ 2 * k * x + 2 * d * (1 - y) := by positivity
  have hvalue : 1 < k * (2 * d * (D - 1) - 1) + 2 * k * x + 2 * d * (1 - y) :=
    by linarith [hmargin, hmore]
  have hcancel : k * u - v =
      k * (2 * d * (D - 1) - 1) + 2 * k * x + 2 * d * (1 - y) := by
    dsimp [u, v]
    ring
  have hpos : 0 < k * u - v := by rw [hcancel]; linarith
  have habs : |k * u - v| ≤ |u| + |v| := by
    calc
      |k * u - v| = |k * u + (-v)| := by congr 1
      _ ≤ |k * u| + |-v| := abs_add_le _ _
      _ = k * |u| + |v| := by rw [abs_mul, abs_of_nonneg hk0, abs_neg]
      _ ≤ |u| + |v| := by
        have hmul := mul_le_mul_of_nonneg_right hk1 (abs_nonneg u)
        nlinarith
  have hGauge : symmetricBridgeTubeGauge d k D (x, (y, z)) = |u| + |v| := by
    simp [symmetricBridgeTubeGauge, u, v]
  rw [hGauge]
  change 1 < |u| + |v|
  calc
    1 < k * (2 * d * (D - 1) - 1) + 2 * k * x + 2 * d * (1 - y) := hvalue
    _ = k * u - v := hcancel.symm
    _ = |k * u - v| := (abs_of_pos hpos).symm
    _ ≤ |u| + |v| := habs

/-- The cubic changes sign exactly once on `[0,1]`. -/
theorem symmetric_bridge_threshold_polynomial_strict_mono
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    symmetricBridgeThresholdPolynomial a < symmetricBridgeThresholdPolynomial b := by
  have hb0 : 0 ≤ b := le_trans ha hab.le
  have hsum : a + b ≤ 2 := by linarith
  have hquad : 0 ≤ a^2 + a * b + b^2 := by positivity
  have hfactor : symmetricBridgeThresholdPolynomial b -
      symmetricBridgeThresholdPolynomial a =
        (b - a) * (2 * (a^2 + a * b + b^2) - 18 * (a + b) + 49) := by
    dsimp [symmetricBridgeThresholdPolynomial]
    ring
  have hbracket : 0 < 2 * (a^2 + a * b + b^2) - 18 * (a + b) + 49 := by
    nlinarith [hquad, hsum]
  have hprod := mul_pos (sub_pos.mpr hab) hbracket
  rw [← hfactor] at hprod
  linarith

/-- The exact hinge-cap boundary is the unique root of the cubic in the
rational interval `(90102/100000, 90103/100000)`. Its approximate value is
`0.901025780796456`. -/
theorem symmetric_bridge_threshold_polynomial_unique_root :
    ∃! κ : ℝ, 90102 / 100000 < κ ∧ κ < 90103 / 100000 ∧
      symmetricBridgeThresholdPolynomial κ = 0 := by
  have hlo : symmetricBridgeThresholdPolynomial (90102 / 100000) < 0 := by
    norm_num [symmetricBridgeThresholdPolynomial]
  have hhi : 0 < symmetricBridgeThresholdPolynomial (90103 / 100000) := by
    norm_num [symmetricBridgeThresholdPolynomial]
  have hcont : ContinuousOn symmetricBridgeThresholdPolynomial
      (Set.Icc (90102 / 100000 : ℝ) (90103 / 100000)) := by
    unfold symmetricBridgeThresholdPolynomial
    fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc
      (symmetricBridgeThresholdPolynomial (90102 / 100000))
      (symmetricBridgeThresholdPolynomial (90103 / 100000)) :=
    ⟨by linarith [hlo], by linarith [hhi]⟩
  obtain ⟨κ, hκIcc, hκzero⟩ :=
    intermediate_value_Icc
      (by norm_num : (90102 / 100000 : ℝ) ≤ 90103 / 100000) hcont hzero
  have hκeq : symmetricBridgeThresholdPolynomial κ = 0 := by linarith [hκzero]
  have hκlo : 90102 / 100000 < κ := by
    by_contra hnot
    have hle : κ ≤ 90102 / 100000 := le_of_not_gt hnot
    have heq : κ = 90102 / 100000 := le_antisymm hle hκIcc.1
    rw [heq] at hκeq
    linarith [hlo]
  have hκhi : κ < 90103 / 100000 := by
    by_contra hnot
    have hge : 90103 / 100000 ≤ κ := le_of_not_gt hnot
    have heq : κ = 90103 / 100000 := le_antisymm hκIcc.2 hge
    rw [heq] at hκeq
    linarith [hhi]
  refine ⟨κ, ⟨hκlo, hκhi, hκeq⟩, ?_⟩
  intro r hr
  rcases hr with ⟨hrlo, hrhi, hrzero⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := symmetric_bridge_threshold_polynomial_strict_mono
      (by linarith : 0 ≤ r) (by linarith : κ ≤ 1) hlt
    rw [hrzero, hκeq] at hmono
    linarith
  · have hmono := symmetric_bridge_threshold_polynomial_strict_mono
      (by linarith : 0 ≤ κ) (by linarith : r ≤ 1) hgt
    rw [hκeq, hrzero] at hmono
    linarith

/-- The unique root separates the two signs of the hinge-cap margin on the
physical pitch interval. -/
theorem symmetric_bridge_threshold_root_signs
    (k κ : ℝ) (hklo : 7 / 9 ≤ k) (hkhi : k < 1)
    (hκlo : 9 / 10 < κ) (hκhi : κ < 91 / 100)
    (hκroot : symmetricBridgeThresholdPolynomial κ = 0) :
    (k < κ ↔ symmetricBridgeThresholdPolynomial k < 0) ∧
    (κ < k ↔ 0 < symmetricBridgeThresholdPolynomial k) := by
  have hk0 : 0 ≤ k := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  constructor
  · constructor
    · intro hlt
      have hmono := symmetric_bridge_threshold_polynomial_strict_mono
        hk0 (by linarith) hlt
      rw [hκroot] at hmono
      exact hmono
    · intro hneg
      by_contra hnot
      have hle : κ ≤ k := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hmono := symmetric_bridge_threshold_polynomial_strict_mono
          hκ0 (by linarith) hlt
        rw [hκroot] at hmono
        linarith
      · subst k
        rw [hκroot] at hneg
        linarith
  · constructor
    · intro hlt
      have hmono := symmetric_bridge_threshold_polynomial_strict_mono
        hκ0 (by linarith) hlt
      rw [hκroot] at hmono
      linarith
    · intro hpos
      by_contra hnot
      have hle : k ≤ κ := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hmono := symmetric_bridge_threshold_polynomial_strict_mono
          hk0 (by linarith) hlt
        rw [hκroot] at hmono
        linarith
      · subst k
        rw [hκroot] at hpos
        linarith

/-- Above the exact cubic threshold, the hinge point that cancels the first
absolute-value term lies in the unit lower square and inside the entrance
tube. Thus the failure of the cap is witnessed throughout the high-pitch side,
not only at the sample `k=24/25`. -/
theorem symmetric_bridge_cubic_positive_hinge_witness
    (d k D : ℝ) (hd0 : 0 ≤ d) (hklo : 9 / 10 ≤ k) (hkhi : k < 1)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4)
    (hpoly : 0 < symmetricBridgeThresholdPolynomial k) :
    let z : ℝ := d * (D - 2)
    0 ≤ z ∧ z ≤ 1 ∧
      symmetricBridgeTubeGauge d k D (0, (1, z)) < 1 := by
  let z : ℝ := d * (D - 2)
  let T : ℝ := k * (2 * d * (D - 1) - 1)
  have hkpos : 0 < k := by linarith
  have hDprod : k * (D - 2) = 4 - 2 * k := by
    calc
      k * (D - 2) = k * D - 2 * k := by ring
      _ = 4 - 2 * k := by rw [hheight]
  have hDgap : 0 < D - 2 := by
    by_contra hnot
    have hnonpos : D - 2 ≤ 0 := le_of_not_gt hnot
    have hmul := mul_nonpos_of_nonneg_of_nonpos hkpos.le hnonpos
    rw [hDprod] at hmul
    linarith [hkhi]
  have hkSq : (9 / 10 : ℝ)^2 ≤ k^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).2 hklo
  have hdSq : d^2 ≤ 19 / 200 := by nlinarith [hunit, hkSq]
  have hfrac : (19 / 200 : ℝ) < (1 / 3)^2 := by norm_num
  have hdlt : d < 1 / 3 :=
    (sq_lt_sq₀ hd0 (by norm_num)).1 (lt_of_le_of_lt hdSq hfrac)
  have hDgapUpper : k * (D - 2) ≤ k * (22 / 9) := by
    rw [hDprod]
    nlinarith [hklo]
  have hDgapUpper' : (D - 2) * k ≤ (22 / 9) * k := by nlinarith [hDgapUpper]
  have hDupper : D - 2 ≤ 22 / 9 :=
    (mul_le_mul_iff_left₀ hkpos).mp hDgapUpper'
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hzBound : z ≤ 22 / 27 := by
    dsimp [z]
    have hmul := mul_le_mul hdlt.le hDupper hDgap.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    nlinarith [hmul]
  have hz1 : z ≤ 1 := by linarith [hzBound]
  have hTupper : T < 1 := by
    dsimp [T]
    exact symmetric_bridge_hinge_margin_lt_one_of_cubic_positive
      d k D hd0 (by linarith [hklo]) hkhi hunit hheight hpoly
  have hfour : 0 < 4 - k := by linarith [hkhi]
  have hbaseNonneg : 0 ≤ 2 * d * (4 - k) :=
    mul_nonneg (mul_nonneg (by norm_num) hd0) hfour.le
  have hTidentity : T + 1 = 2 * d * (4 - k) + (1 - k) := by
    dsimp [T]
    calc
      k * (2 * d * (D - 1) - 1) + 1 = 2 * d * (k * D - k) - k + 1 := by ring
      _ = 2 * d * (4 - k) + (1 - k) := by rw [hheight]; ring
  have hTlower : -1 < T := by
    have hsum : 0 < 2 * d * (4 - k) + (1 - k) := by linarith [hbaseNonneg, hkhi]
    rw [← hTidentity] at hsum
    linarith
  have hAbsT : |T| < 1 := abs_lt.mpr ⟨hTlower, hTupper⟩
  have hfirst : 0 - z + d * (D - 2) = 0 := by dsimp [z]; ring
  have hsecond : -k * (0 + z + d * D - 1) + 2 * d * (1 - 1) = -T := by
    dsimp [z, T]
    ring
  have hGauge : symmetricBridgeTubeGauge d k D (0, (1, z)) = |T| := by
    unfold symmetricBridgeTubeGauge
    dsimp
    rw [hfirst, hsecond]
    simp [abs_neg]
  refine ⟨hz0, ?_⟩
  constructor
  · exact hz1
  · rw [hGauge]
    exact hAbsT

theorem merged_bridge_endpoints_match_material_markers :
    Stress.mergedBridgeMaterialToWorld 0 (-1 / Real.sqrt 2) 0 =
      mergedBridgeLowerEndpoint ∧
    Stress.mergedBridgeMaterialToWorld (32 / 7) (-1 / Real.sqrt 2) 0 =
      mergedBridgeUpperEndpoint := by
  constructor
  · simpa [mergedBridgeLowerEndpoint] using Stress.merged_bridge_marker_coordinates.1
  · simpa [mergedBridgeUpperEndpoint] using Stress.merged_bridge_marker_coordinates.2

theorem merged_bridge_middle_endpoint_matches_material_marker :
    Stress.mergedBridgeMaterialToWorld (25 / 7) (1 / Real.sqrt 2) 0 =
      mergedBridgeMiddleEndpoint := by
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  apply Prod.ext
  · dsimp [Stress.mergedBridgeMaterialToWorld, mergedBridgeMiddleEndpoint]
    field_simp [ne_of_gt hspos]
    ring
  · apply Prod.ext
    · dsimp [Stress.mergedBridgeMaterialToWorld, mergedBridgeMiddleEndpoint]
      norm_num
    · dsimp [Stress.mergedBridgeMaterialToWorld, mergedBridgeMiddleEndpoint]
      field_simp [ne_of_gt hspos]
      ring

/-- The endpoint displacement is exactly `(32/7) * e` for the stated unit
bridge direction `e = (sqrt 30/16, 7/8, sqrt 30/16)`. -/
theorem merged_bridge_chord_has_declared_pose :
    mergedBridgeUpperEndpoint.1 - mergedBridgeLowerEndpoint.1 = 2 * Real.sqrt 30 / 7 ∧
    mergedBridgeUpperEndpoint.2.1 - mergedBridgeLowerEndpoint.2.1 = 4 ∧
    mergedBridgeUpperEndpoint.2.2 - mergedBridgeLowerEndpoint.2.2 = 2 * Real.sqrt 30 / 7 ∧
    (Real.sqrt 30 / 16)^2 + (7 / 8 : ℝ)^2 + (Real.sqrt 30 / 16)^2 = 1 := by
  have hsqrtSq : (Real.sqrt 30 : ℝ)^2 = 30 :=
    Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [mergedBridgeUpperEndpoint, mergedBridgeLowerEndpoint]
    ring
  · simp [mergedBridgeUpperEndpoint, mergedBridgeLowerEndpoint]
    ring
  · simp [mergedBridgeUpperEndpoint, mergedBridgeLowerEndpoint]
    ring
  · rw [show (Real.sqrt 30 / 16)^2 = (Real.sqrt 30)^2 / 16^2 by exact div_pow _ _ _]
    rw [hsqrtSq]
    norm_num

/-- In the fixed bridge pose, this is the gauge of the transported entrance
square tube used by the local lower-hinge estimate. -/
noncomputable def mergedBridgeEntryGauge (point : K4Point) : ℝ :=
  |point.1 - point.2.2 + 9 * Real.sqrt 30 / 56|
    + (7 / 8) * (point.1 + point.2.2 + 2 * Real.sqrt 30 / 7 - 1)
    + (Real.sqrt 30 / 8) * (1 - point.2.1)

/-- A material point in the entrance diamond has transported tube gauge at
most one at the fixed bridge pose. -/
theorem merged_bridge_material_square_implies_tube_gauge_bound
    (station h g : ℝ) (hsquare : |h| + |g| ≤ 1 / Real.sqrt 2) :
    Stress.mergedBridgeTubeGauge
      (Stress.mergedBridgeMaterialToWorld station h g) ≤ 1 := by
  rw [Stress.merged_bridge_material_to_world_gauge_identity]
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc
    Real.sqrt 2 * (|h| + |g|) ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hsquare hspos.le
    _ = 1 := by field_simp [ne_of_gt hspos]

/-- On the lower core wall the transported entrance tube gauge equals the
linear expression ruled out by the local bridge-hinge estimate. -/
theorem merged_bridge_tube_gauge_eq_entry_functional_on_lower_wall
    (y z : ℝ) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) :
    Stress.mergedBridgeTubeGauge (0, (y, z)) =
      mergedBridgeEntryGauge (0, (y, z)) := by
  have hsqrtGt : (7 / 2 : ℝ) < Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hshift : 0 ≤ z + 2 * Real.sqrt 30 / 7 - 1 := by
    linarith [hz0, hsqrtGt]
  have hsecond :
      -(7 / 8 : ℝ) * (z + 2 * Real.sqrt 30 / 7 - 1)
        + (Real.sqrt 30 / 8) * (y - 1) ≤ 0 := by
    have hfirst := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) hshift
    have hlast := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0 : ℝ) ≤ Real.sqrt 30 / 8) (by linarith : y - 1 ≤ 0)
    linarith
  unfold Stress.mergedBridgeTubeGauge mergedBridgeEntryGauge
  dsimp
  simp only [zero_add]
  rw [abs_of_nonpos hsecond]
  ring

/-- The lower-hinge tube obstruction survives arbitrary axial placement of
the wall contact: the height coordinate may be any real number. -/
theorem merged_bridge_hinge_gauge_exceeds_one_for_any_z
    (x y z : ℝ) (hx0 : 0 ≤ x) (hy1 : y ≤ 1) :
    Stress.mergedBridgeTubeGauge (x, (y, z)) > 1 := by
  let A : ℝ := 9 * Real.sqrt 30 / 56
  let B : ℝ := 2 * Real.sqrt 30 / 7 - 1
  let k : ℝ := 7 / 8
  let c : ℝ := Real.sqrt 30 / 8
  let u : ℝ := x - z + A
  let v : ℝ := -k * (x + z + B) + c * (y - 1)
  have hk0 : 0 ≤ k := by dsimp [k]; norm_num
  have hk1 : k ≤ 1 := by dsimp [k]; norm_num
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hxterm : 0 ≤ 2 * k * x := by positivity
  have hyterm : 0 ≤ c * (1 - y) := mul_nonneg hc0 (by linarith)
  have hsqrt : 24 / 5 < Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hbase : 1 < k * (A + B) := by
    dsimp [A, B, k]
    nlinarith [hsqrt]
  have hvalue : 1 < k * (A + B + 2 * x) + c * (1 - y) := by
    have hdecomp :
        k * (A + B + 2 * x) + c * (1 - y) =
          k * (A + B) + (2 * k * x + c * (1 - y)) := by ring
    rw [hdecomp]
    linarith [hbase, hxterm, hyterm]
  have hcancel : k * u - v = k * (A + B + 2 * x) + c * (1 - y) := by
    dsimp [u, v]
    ring
  have hpos : 0 < k * u - v := by rw [hcancel]; linarith
  have habs : |k * u - v| ≤ |u| + |v| := by
    calc
      |k * u - v| = |k * u + (-v)| := by congr 1
      _ ≤ |k * u| + |-v| := abs_add_le _ _
      _ = k * |u| + |v| := by rw [abs_mul, abs_of_nonneg hk0, abs_neg]
      _ ≤ |u| + |v| := by
        have hmul := mul_le_mul_of_nonneg_right hk1 (abs_nonneg u)
        nlinarith
  have hGauge : Stress.mergedBridgeTubeGauge (x, (y, z)) = |u| + |v| := by
    simp [Stress.mergedBridgeTubeGauge, u, v, A, B, k, c]
    ring_nf
  rw [hGauge]
  change 1 < |u| + |v|
  calc
    1 < k * (A + B + 2 * x) + c * (1 - y) := hvalue
    _ = k * u - v := hcancel.symm
    _ = |k * u - v| := (abs_of_pos hpos).symm
    _ ≤ |u| + |v| := habs

/-- The marked endpoints lie strictly in the lower and upper exterior wings
of `K4`, respectively. -/
theorem merged_bridge_endpoints_in_k4_wings :
    mergedBridgeLowerEndpoint ∈ k4LowerStrictWing ∧
      mergedBridgeUpperEndpoint ∈ k4UpperStrictWing := by
  have hsqrtSq : (Real.sqrt 30 : ℝ)^2 = 30 :=
    Real.sq_sqrt (by norm_num)
  have hsqrtPos : 0 < Real.sqrt 30 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtLt16 : Real.sqrt 30 < 16 := by nlinarith [hsqrtSq]
  have hdPos : 0 < Real.sqrt 30 / 16 := by positivity
  have hdLt1 : Real.sqrt 30 / 16 < 1 := by nlinarith
  have hDgap : 0 < (32 / 7 : ℝ) - 1 := by norm_num
  constructor
  · simp only [mergedBridgeLowerEndpoint, k4LowerStrictWing, Set.mem_prod,
      Set.mem_Iio, Set.mem_Icc]
    refine ⟨by nlinarith [mul_pos hdPos hDgap], ?_⟩
    norm_num
    constructor
    · linarith
    · linarith
  · simp only [mergedBridgeUpperEndpoint, k4UpperStrictWing, Set.mem_prod,
      Set.mem_Icc, Set.mem_Ioi]
    refine ⟨⟨hdPos.le, hdLt1.le⟩, ?_⟩
    constructor
    · norm_num
    · nlinarith [mul_pos hdPos hDgap]

theorem k4_lower_strict_wing_y_bounds (point : K4Point)
    (hpoint : point ∈ k4LowerStrictWing) :
    0 ≤ point.2.1 ∧ point.2.1 ≤ 1 := by
  change point.1 ∈ Set.Iio (0 : ℝ) ∧
    point.2 ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) at hpoint
  have hy : point.2.1 ∈ Set.Icc (0 : ℝ) 1 := (Set.mem_prod.mp hpoint.2).1
  exact Set.mem_Icc.mp hy

theorem k4_upper_strict_wing_y_lower (point : K4Point)
    (hpoint : point ∈ k4UpperStrictWing) :
    5 ≤ point.2.1 := by
  change point.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    point.2 ∈ (Set.Icc (5 : ℝ) 6 ×ˢ Set.Ioi (1 : ℝ)) at hpoint
  have hy : point.2.1 ∈ Set.Icc (5 : ℝ) 6 := (Set.mem_prod.mp hpoint.2).1
  exact (Set.mem_Icc.mp hy).1

theorem k4_core_region_x_upper (point : K4Point)
    (hpoint : point ∈ k4CoreRegion) :
    point.1 ≤ 1 := by
  change point.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    point.2 ∈ (Set.Icc (0 : ℝ) 6 ×ˢ Set.Icc (0 : ℝ) 1) at hpoint
  exact (Set.mem_Icc.mp hpoint.1).2

/-- The lower and upper marker heights force zero vertical translation. The
middle `B` support marker at station `25/7` forces the horizontal `x`
translation to be nonpositive. -/
theorem merged_bridge_translation_offsets_from_markers
    (ox oy oz : ℝ)
    (hlowerWing : mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint ∈
      k4LowerStrictWing)
    (hupperWing : mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint ∈
      k4UpperStrictWing)
    (hmiddleCore : mergedBridgeTranslate ox oy oz mergedBridgeMiddleEndpoint ∈
      k4CoreRegion) :
    ox ≤ 0 ∧ oy = 0 := by
  let lower := mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint
  let upper := mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint
  let middle := mergedBridgeTranslate ox oy oz mergedBridgeMiddleEndpoint
  have hLowerY := k4_lower_strict_wing_y_bounds lower (by simpa [lower] using hlowerWing)
  have hUpperY := k4_upper_strict_wing_y_lower upper (by simpa [upper] using hupperWing)
  have hMiddleX := k4_core_region_x_upper middle (by simpa [middle] using hmiddleCore)
  have hLowerYeq : lower.2.1 = oy + 1 := by
    simp [lower, mergedBridgeTranslate, mergedBridgeLowerEndpoint]
  have hUpperYeq : upper.2.1 = oy + 5 := by
    simp [upper, mergedBridgeTranslate, mergedBridgeUpperEndpoint]
  have hMiddleXeq : middle.1 = ox + 1 := by
    simp [middle, mergedBridgeTranslate, mergedBridgeMiddleEndpoint]
  constructor
  · rw [hMiddleXeq] at hMiddleX
    linarith
  · rw [hLowerYeq] at hLowerY
    rw [hUpperYeq] at hUpperY
    linarith [hLowerY.2, hUpperY]

theorem merged_bridge_vertical_offset_from_wing_markers
    (ox oy oz : ℝ)
    (hlowerWing : mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint ∈
      k4LowerStrictWing)
    (hupperWing : mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint ∈
      k4UpperStrictWing) :
    oy = 0 := by
  let lower := mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint
  let upper := mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint
  have hLowerY := k4_lower_strict_wing_y_bounds lower (by simpa [lower] using hlowerWing)
  have hUpperY := k4_upper_strict_wing_y_lower upper (by simpa [upper] using hupperWing)
  have hLowerYeq : lower.2.1 = oy + 1 := by
    simp [lower, mergedBridgeTranslate, mergedBridgeLowerEndpoint]
  have hUpperYeq : upper.2.1 = oy + 5 := by
    simp [upper, mergedBridgeTranslate, mergedBridgeUpperEndpoint]
  rw [hLowerYeq] at hLowerY
  rw [hUpperYeq] at hUpperY
  linarith [hLowerY.2, hUpperY]

/-- At a height strictly between the two elbow layers, a point of the exact
`K4` corridor belongs to the core region. -/
theorem k4_corridor_middle_height_is_core (point : K4Point)
    (hcorridor : point ∈ k4CorridorRegion)
    (hylo : 1 < point.2.1) (hyhi : point.2.1 < 5) :
    point ∈ k4CoreRegion := by
  change (point ∈ k4LowerClosure ∪ k4CoreRegion) ∨
    point ∈ k4UpperClosure at hcorridor
  rcases hcorridor with hLC | hUpper
  · rcases hLC with hLower | hCore
    · have hLowerY : point.2.1 ≤ 1 := by
        change point.1 ∈ Set.Iic (0 : ℝ) ∧
          point.2 ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) at hLower
        have hy : point.2.1 ∈ Set.Icc (0 : ℝ) 1 := (Set.mem_prod.mp hLower.2).1
        exact (Set.mem_Icc.mp hy).2
      linarith
    · exact hCore
  · have hUpperY : 5 ≤ point.2.1 := by
      change point.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        point.2 ∈ (Set.Icc (5 : ℝ) 6 ×ˢ Set.Ici (1 : ℝ)) at hUpper
      have hy : point.2.1 ∈ Set.Icc (5 : ℝ) 6 := (Set.mem_prod.mp hUpper.2).1
      exact (Set.mem_Icc.mp hy).1
    linarith

/-- The fixed bridge obstruction is stable under all translations compatible
with its three marked support points. The endpoint wings force `oy=0`; the
middle core marker forces `ox≤0`. No sign restriction on the remaining `z`
offset is needed by the hinge estimate. -/
theorem merged_bridge_translated_body_no_connected_extension
    {body : Set K4Point} (ox oy oz : ℝ)
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ k4CorridorRegion)
    (hmaterialSquare : ∀ point, point ∈ body →
      ∃ station h g,
        mergedBridgeRelative ox oy oz point =
          Stress.mergedBridgeMaterialToWorld station h g ∧
          |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerMarkerBody : mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint ∈ body)
    (hupperMarkerBody : mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint ∈ body)
    (hmiddleMarkerBody : mergedBridgeTranslate ox oy oz mergedBridgeMiddleEndpoint ∈ body)
    (hlowerMarkerWing : mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint ∈
      k4LowerStrictWing)
    (hupperMarkerWing : mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint ∈
      k4UpperStrictWing) :
    False := by
  have hoy := merged_bridge_vertical_offset_from_wing_markers
    ox oy oz hlowerMarkerWing hupperMarkerWing
  let middle := mergedBridgeTranslate ox oy oz mergedBridgeMiddleEndpoint
  have hmiddleY : middle.2.1 = oy + 33 / 8 := by
    simp [middle, mergedBridgeTranslate, mergedBridgeMiddleEndpoint]
  have hmiddleCorridor : middle ∈ k4CorridorRegion :=
    hcorridor hmiddleMarkerBody
  have hmiddleCore : middle ∈ k4CoreRegion := by
    apply k4_corridor_middle_height_is_core middle hmiddleCorridor
    · rw [hmiddleY, hoy]
      norm_num
    · rw [hmiddleY, hoy]
      norm_num
  have hshift := merged_bridge_translation_offsets_from_markers
    ox oy oz hlowerMarkerWing hupperMarkerWing hmiddleCore
  have hlowerNonempty : (body ∩ k4LowerStrictWing).Nonempty :=
    ⟨mergedBridgeTranslate ox oy oz mergedBridgeLowerEndpoint,
      hlowerMarkerBody, hlowerMarkerWing⟩
  have hupperNonempty : (body ∩ k4UpperStrictWing).Nonempty :=
    ⟨mergedBridgeTranslate ox oy oz mergedBridgeUpperEndpoint,
      hupperMarkerBody, hupperMarkerWing⟩
  obtain ⟨point, other, hpointBody, _, hpointWall, _, _⟩ :=
    compact_connected_body_has_k4_ordered_core_contacts
      hbodyCompact hbodyConnected hcorridor hlowerNonempty hupperNonempty
  have hpointWallCoords :
      point.1 = 0 ∧ 0 ≤ point.2.1 ∧ point.2.1 ≤ 1 ∧
        0 ≤ point.2.2 ∧ point.2.2 ≤ 1 := by
    have h := hpointWall
    simp [k4LowerWall] at h
    rcases h with ⟨hx, hlo, hhi⟩
    exact ⟨hx, (Prod.mk_le_mk.mp hlo).1, (Prod.mk_le_mk.mp hhi).1,
      (Prod.mk_le_mk.mp hlo).2, (Prod.mk_le_mk.mp hhi).2⟩
  let relative := mergedBridgeRelative ox oy oz point
  have hrelativeX : 0 ≤ relative.1 := by
    dsimp [relative, mergedBridgeRelative]
    rw [hpointWallCoords.1]
    linarith [hshift.1]
  have hrelativeY : relative.2.1 ≤ 1 := by
    dsimp [relative, mergedBridgeRelative]
    rw [hshift.2]
    simpa using hpointWallCoords.2.2.1
  have hinside : Stress.mergedBridgeTubeGauge relative ≤ 1 := by
    obtain ⟨station, h, g, hmap, hsquare⟩ := hmaterialSquare point hpointBody
    change Stress.mergedBridgeTubeGauge
      (mergedBridgeRelative ox oy oz point) ≤ 1
    rw [hmap]
    exact merged_bridge_material_square_implies_tube_gauge_bound
      station h g hsquare
  have houtside := merged_bridge_hinge_gauge_exceeds_one_for_any_z
    relative.1 relative.2.1 relative.2.2 hrelativeX hrelativeY
  linarith

/-- Connected-body exclusion for the full low-pitch side of the symmetric
bridge family, up to the exact cubic threshold.
The lower and upper markers have a height gap four, while the `B` marker at
station `D-1` lies in the central core. These three placement facts determine
the relevant translation signs; the hinge estimate allows any remaining
third-coordinate displacement. -/
theorem symmetric_bridge_translated_body_no_connected_extension
    {body : Set K4Point} (ox oy oz d k D : ℝ)
    (hd0 : 0 ≤ d) (hklo : 7 / 9 ≤ k) (hklt : k < 1)
    (hunit : k^2 + 2 * d^2 = 1) (hheight : k * D = 4)
    (hpoly : symmetricBridgeThresholdPolynomial k < 0)
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ k4CorridorRegion)
    (hmaterialSquare : ∀ point, point ∈ body →
      ∃ station h g,
        mergedBridgeRelative ox oy oz point =
          symmetricBridgeMaterialToWorld d k D station h g ∧
          |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerMarkerBody :
      mergedBridgeTranslate ox oy oz
        (symmetricBridgeMaterialToWorld d k D 0 (-1 / Real.sqrt 2) 0) ∈ body)
    (hupperMarkerBody :
      mergedBridgeTranslate ox oy oz
        (symmetricBridgeMaterialToWorld d k D D (-1 / Real.sqrt 2) 0) ∈ body)
    (hmiddleMarkerBody :
      mergedBridgeTranslate ox oy oz
        (symmetricBridgeMaterialToWorld d k D (D - 1) (1 / Real.sqrt 2) 0) ∈ body)
    (hlowerMarkerWing :
      mergedBridgeTranslate ox oy oz
        (symmetricBridgeMaterialToWorld d k D 0 (-1 / Real.sqrt 2) 0)
          ∈ k4LowerStrictWing)
    (hupperMarkerWing :
      mergedBridgeTranslate ox oy oz
        (symmetricBridgeMaterialToWorld d k D D (-1 / Real.sqrt 2) 0)
          ∈ k4UpperStrictWing) :
    False := by
  let lower := mergedBridgeTranslate ox oy oz
    (symmetricBridgeMaterialToWorld d k D 0 (-1 / Real.sqrt 2) 0)
  let upper := mergedBridgeTranslate ox oy oz
    (symmetricBridgeMaterialToWorld d k D D (-1 / Real.sqrt 2) 0)
  let middle := mergedBridgeTranslate ox oy oz
    (symmetricBridgeMaterialToWorld d k D (D - 1) (1 / Real.sqrt 2) 0)
  have hLowerYBounds := k4_lower_strict_wing_y_bounds lower
    (by simpa [lower] using hlowerMarkerWing)
  have hUpperYLower := k4_upper_strict_wing_y_lower upper
    (by simpa [upper] using hupperMarkerWing)
  have hLowerY : lower.2.1 = oy + 1 := by
    dsimp [lower, mergedBridgeTranslate, symmetricBridgeMaterialToWorld]
    ring
  have hUpperY : upper.2.1 = oy + 1 + k * D := by
    dsimp [upper, mergedBridgeTranslate, symmetricBridgeMaterialToWorld]
    ring
  have hoy : oy = 0 := by
    rw [hLowerY] at hLowerYBounds
    rw [hUpperY, hheight] at hUpperYLower
    linarith [hLowerYBounds.2, hUpperYLower]
  have hMiddleY : middle.2.1 = oy + 1 + k * (D - 1) := by
    dsimp [middle, mergedBridgeTranslate, symmetricBridgeMaterialToWorld]
    ring
  have hMiddleY' : middle.2.1 = 5 - k := by
    rw [hMiddleY, hoy]
    calc
      0 + 1 + k * (D - 1) = 1 + k * D - k := by ring
      _ = 5 - k := by rw [hheight]; norm_num
  have hMiddleInCorridor : middle ∈ k4CorridorRegion := hcorridor hmiddleMarkerBody
  have hMiddleHeightLo : 1 < middle.2.1 := by
    rw [hMiddleY']
    linarith [hklt]
  have hMiddleHeightHi : middle.2.1 < 5 := by
    rw [hMiddleY']
    linarith [hklo]
  have hMiddleCore := k4_corridor_middle_height_is_core middle
    hMiddleInCorridor hMiddleHeightLo hMiddleHeightHi
  have hMiddleX : middle.1 = ox + 1 := by
    dsimp [middle, mergedBridgeTranslate, symmetricBridgeMaterialToWorld]
    have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp [ne_of_gt hspos]
    ring
  have hox : ox ≤ 0 := by
    have hxUpper := k4_core_region_x_upper middle hMiddleCore
    rw [hMiddleX] at hxUpper
    linarith
  have hlowerNonempty : (body ∩ k4LowerStrictWing).Nonempty :=
    ⟨lower, hlowerMarkerBody, hlowerMarkerWing⟩
  have hupperNonempty : (body ∩ k4UpperStrictWing).Nonempty :=
    ⟨upper, hupperMarkerBody, hupperMarkerWing⟩
  obtain ⟨point, other, hpointBody, _, hpointWall, _, _⟩ :=
    compact_connected_body_has_k4_ordered_core_contacts
      hbodyCompact hbodyConnected hcorridor hlowerNonempty hupperNonempty
  have hpointWallCoords :
      point.1 = 0 ∧ 0 ≤ point.2.1 ∧ point.2.1 ≤ 1 ∧
        0 ≤ point.2.2 ∧ point.2.2 ≤ 1 := by
    have h := hpointWall
    simp [k4LowerWall] at h
    rcases h with ⟨hx, hlo, hhi⟩
    exact ⟨hx, (Prod.mk_le_mk.mp hlo).1, (Prod.mk_le_mk.mp hhi).1,
      (Prod.mk_le_mk.mp hlo).2, (Prod.mk_le_mk.mp hhi).2⟩
  let relative := mergedBridgeRelative ox oy oz point
  have hrelativeX : 0 ≤ relative.1 := by
    dsimp [relative, mergedBridgeRelative]
    rw [hpointWallCoords.1]
    linarith [hox]
  have hrelativeY : relative.2.1 ≤ 1 := by
    dsimp [relative, mergedBridgeRelative]
    rw [hoy]
    simpa using hpointWallCoords.2.2.1
  have hinside : symmetricBridgeTubeGauge d k D relative ≤ 1 := by
    obtain ⟨station, h, g, hmap, hsquare⟩ := hmaterialSquare point hpointBody
    change symmetricBridgeTubeGauge d k D
      (mergedBridgeRelative ox oy oz point) ≤ 1
    rw [hmap]
    exact symmetric_bridge_material_square_in_tube d k D station h g hunit hsquare
  have houtside := symmetric_bridge_hinge_gauge_exceeds_one_for_cubic_negative
    relative.1 relative.2.1 relative.2.2 d k D
    hrelativeX hrelativeY hd0 hklo hklt hunit hheight hpoly
  linarith

/-- A compact connected body in a strict `K4` pose cannot contain both marked
bridge endpoints and remain inside the transported entrance square tube.

The topological step is `compact_connected_body_has_k4_ordered_core_contacts`:
it forces a point on the lower core wall. The exact local gauge estimate then
puts that point outside the entrance tube. The theorem is specific to this
fixed bridge pose and the displayed gauge assumption. -/
theorem merged_bridge_pose_no_connected_entry_tube_body
    {body : Set K4Point}
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ k4CorridorRegion)
    (hmaterialSquare : ∀ point, point ∈ body →
      ∃ station h g,
        point = Stress.mergedBridgeMaterialToWorld station h g ∧
          |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerEndpoint : mergedBridgeLowerEndpoint ∈ body)
    (hupperEndpoint : mergedBridgeUpperEndpoint ∈ body) :
    False := by
  have hEndpoints := merged_bridge_endpoints_in_k4_wings
  have hlowerWing : (body ∩ k4LowerStrictWing).Nonempty :=
    ⟨mergedBridgeLowerEndpoint, hlowerEndpoint, hEndpoints.1⟩
  have hupperWing : (body ∩ k4UpperStrictWing).Nonempty :=
    ⟨mergedBridgeUpperEndpoint, hupperEndpoint, hEndpoints.2⟩
  obtain ⟨point, other, hpointBody, _, hpointWall, _, _⟩ :=
    compact_connected_body_has_k4_ordered_core_contacts
      hbodyCompact hbodyConnected hcorridor hlowerWing hupperWing
  have hpointWallCoords := hpointWall
  simp [k4LowerWall] at hpointWallCoords
  rcases hpointWallCoords with ⟨hx, hy, hz⟩
  have hx0 : 0 ≤ point.1 := by linarith
  have hy1 : point.2.1 ≤ 1 := hz.1
  have hz0 : 0 ≤ point.2.2 := hy.2
  have hTubeBound : Stress.mergedBridgeTubeGauge point ≤ 1 := by
    obtain ⟨station, h, g, hpose, hsquare⟩ := hmaterialSquare point hpointBody
    rw [hpose]
    exact merged_bridge_material_square_implies_tube_gauge_bound
      station h g hsquare
  have hGaugeEq : Stress.mergedBridgeTubeGauge point =
      mergedBridgeEntryGauge point := by
    have h := merged_bridge_tube_gauge_eq_entry_functional_on_lower_wall
      point.2.1 point.2.2 hy1 hz0
    have hpointEq : point = (0, (point.2.1, point.2.2)) := by
      cases point with
      | mk x yz =>
        rcases yz with ⟨y, z⟩
        change x = 0 at hx
        subst x
        rfl
    rw [hpointEq]
    exact h
  have hmiss : 1 < mergedBridgeEntryGauge point := by
    simpa [mergedBridgeEntryGauge] using
      Stress.merged_bridge_lower_hinge_misses_entry_tube
        point.1 point.2.1 point.2.2 hx0 hy1 hz0
  have hmissTube : 1 < Stress.mergedBridgeTubeGauge point := by
    rw [hGaugeEq]
    exact hmiss
  linarith

end OrourkeSofa

#print axioms OrourkeSofa.merged_bridge_endpoints_match_material_markers
#print axioms OrourkeSofa.merged_bridge_material_square_implies_tube_gauge_bound
#print axioms OrourkeSofa.merged_bridge_hinge_gauge_exceeds_one_for_any_z
#print axioms OrourkeSofa.merged_bridge_translation_offsets_from_markers
#print axioms OrourkeSofa.merged_bridge_translated_body_no_connected_extension
#print axioms OrourkeSofa.symmetric_bridge_tube_gauge_identity
#print axioms OrourkeSofa.symmetric_bridge_material_square_in_tube
#print axioms OrourkeSofa.symmetric_bridge_hinge_gauge_exceeds_one_any_z
#print axioms OrourkeSofa.symmetric_bridge_hinge_gauge_exceeds_one_for_cubic_negative
#print axioms OrourkeSofa.symmetric_bridge_translated_body_no_connected_extension
#print axioms OrourkeSofa.symmetric_bridge_hinge_cap_iff_cubic_negative
#print axioms OrourkeSofa.symmetric_bridge_threshold_polynomial_strict_mono
#print axioms OrourkeSofa.symmetric_bridge_threshold_polynomial_unique_root
#print axioms OrourkeSofa.symmetric_bridge_threshold_root_signs
#print axioms OrourkeSofa.symmetric_bridge_cubic_positive_hinge_witness
#print axioms OrourkeSofa.Stress.merged_bridge_material_to_world_gauge_identity
#print axioms OrourkeSofa.Stress.merged_bridge_marker_coordinates
#print axioms OrourkeSofa.merged_bridge_endpoints_in_k4_wings
#print axioms OrourkeSofa.merged_bridge_chord_has_declared_pose
#print axioms OrourkeSofa.merged_bridge_pose_no_connected_entry_tube_body
