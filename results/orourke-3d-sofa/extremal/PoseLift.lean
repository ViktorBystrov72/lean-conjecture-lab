import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

namespace OrourkeSofa

open Set

/-- Mandatory heights on two interlaced families of positive angles rule out
any continuous lift from angle zero to a positive angle. -/
theorem no_continuous_lift_of_alternating_heights
    {angle height : ℝ → ℝ} {low high : ℝ}
    (ha : ContinuousOn angle (Icc (0 : ℝ) 1))
    (hh : ContinuousOn height (Icc (0 : ℝ) 1))
    (hstart : angle 0 = 0) (hend : 0 < angle 1) (hsep : low < high)
    (halt : ∀ b > 0, ∃ u v : ℝ, 0 < u ∧ u < b ∧ 0 < v ∧ v < b ∧
      (∀ s ∈ Icc (0 : ℝ) 1, angle s = u → height s ≤ low) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, angle s = v → high ≤ height s)) : False := by
  let zeros : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | angle s = 0}
  have hclosed : IsClosed zeros := isClosed_Icc.isClosed_eq ha continuousOn_const
  have hcompact : IsCompact zeros :=
    isCompact_Icc.of_isClosed_subset hclosed (fun _ hs => hs.1)
  have hnonempty : zeros.Nonempty := ⟨0, ⟨by norm_num, hstart⟩⟩
  let z := sSup zeros
  have hgreatest : IsGreatest zeros z := hcompact.isGreatest_sSup hnonempty
  have hz : z ∈ Icc (0 : ℝ) 1 ∧ angle z = 0 := hgreatest.1
  have hzone : z < 1 := by
    refine lt_of_le_of_ne hz.1.2 ?_
    intro e
    exact hend.ne' (e ▸ hz.2)
  let e := (high - low) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hh z hz.1) e he
  let r := z + min (δ / 2) ((1 - z) / 2)
  have hzr : z < r := by
    unfold r
    have : 0 < min (δ / 2) ((1 - z) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hrd : r - z < δ := by
    unfold r
    linarith [min_le_left (δ / 2) ((1 - z) / 2)]
  have hrone : r ≤ 1 := by
    unfold r
    linarith [min_le_right (δ / 2) ((1 - z) / 2)]
  have hrpos : 0 < angle r := by
    by_contra! hn
    have hsub : Icc r 1 ⊆ Icc (0 : ℝ) 1 :=
      fun _ hs => ⟨hz.1.1.trans (hzr.le.trans hs.1), hs.2⟩
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc hrone (ha.mono hsub)
      (show (0 : ℝ) ∈ Icc (angle r) (angle 1) from ⟨hn, hend.le⟩)
    have hs_zero : s ∈ zeros := ⟨hsub hs, hzero⟩
    exact (hzr.trans_le hs.1).not_ge (hgreatest.2 hs_zero)
  obtain ⟨u, v, hu, hur, hv, hvr, hlow, hhigh⟩ := halt (angle r) hrpos
  have hit (w : ℝ) (hw0 : 0 < w) (hwr : w < angle r) :
      ∃ s ∈ Icc (0 : ℝ) 1, angle s = w ∧ dist s z < δ := by
    have hsub : Icc z r ⊆ Icc (0 : ℝ) 1 :=
      fun _ hs => ⟨hz.1.1.trans hs.1, hs.2.trans hrone⟩
    have hlevel : w ∈ Icc (angle z) (angle r) := ⟨hz.2 ▸ hw0.le, hwr.le⟩
    obtain ⟨s, hs, hs_angle⟩ := intermediate_value_Icc hzr.le (ha.mono hsub) hlevel
    refine ⟨s, hsub hs, hs_angle, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  obtain ⟨su, hsu, hsu_angle, hsu_dist⟩ := hit u hu hur
  obtain ⟨sv, hsv, hsv_angle, hsv_dist⟩ := hit v hv hvr
  have hu_close := hnear hsu hsu_dist
  have hv_close := hnear hsv hsv_dist
  rw [Real.dist_eq, abs_lt] at hu_close hv_close
  have hlow' := hlow su hsu hsu_angle
  have hhigh' := hhigh sv hsv hsv_angle
  dsimp [e] at hu_close hv_close
  linarith only [hu_close.1, hv_close.2, hlow', hhigh', hsep]

/-- The interval factor of the example compensates for the change in planar
width under every small tilt in the specified polar chart. -/
theorem horizontal_width_survives_tilt (w w' diameter tilt component k : ℝ)
    (hd : 0 ≤ diameter) (hdmax : diameter ≤ 6/5)
    (ht : 0 ≤ tilt) (htmax : tilt ≤ 1/4) (hc : 0 ≤ component) (hk : 0 ≤ k)
    (hwidth : w' ≥ w - diameter * (component * tilt / (1 + k))) :
    w' + component/2 ≥ w + component/5 := by
  have hden : 0 < 1 + k := by linarith
  have hdiv : component * tilt / (1 + k) ≤ component * tilt := by
    apply (div_le_iff₀ hden).2
    have hm := mul_nonneg (mul_nonneg hc ht) hk
    linarith only [hm, show component * tilt * (1 + k) = component * tilt +
      component * tilt * k by ring]
  have hd1 := mul_le_mul_of_nonneg_left hdiv hd
  have ht1 := mul_le_mul_of_nonneg_left htmax hc
  have hd2 := mul_le_mul_of_nonneg_right hdmax (mul_nonneg hc ht)
  linarith only [hwidth, hd1, ht1, hd2]

/-- The two facing wall conditions in the example force separated heights. -/
theorem alternating_height_ranges (t a b : ℝ)
    (ha : -(13/20) ≤ a) (hb : b ≤ 13/20) :
    (a + t ≤ 1 → t ≤ 33/20) ∧ (5 ≤ b + t → 87/20 ≤ t) := by
  constructor <;> intro h <;> linarith

/-- Middle translations at nearby orientations share the interval from the
same marked opposite pair, once both depths remain strict. -/
theorem middle_translation_near_tight_pair (L U L' U' t t' σ e : ℝ)
    (hgap : U - L ≤ σ) (hL : L - e ≤ L') (hU : U' ≤ U + e)
    (ht : L ≤ t ∧ t ≤ U) (ht' : L' ≤ t' ∧ t' ≤ U') :
    |t' - t| ≤ σ + e := by
  exact abs_le.mpr ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩

theorem shortened_trace_clearance (a δ r : ℝ) (ha : 0 < a)
    (hδ : δ = a / 48) (hr : r < 3 * δ) : 12 * r < a := by
  linarith

/-- Both points needed for the shifted intersection lie in the old height
window of an inner material ball. -/
theorem erosion_height_window (p y δ h : ℝ) (hh : 0 ≤ h)
    (hnear : |y - (p + h/2)| ≤ δ - h/2) :
    |y-p| ≤ δ ∧ |y-h-p| ≤ δ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hnear
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The two marked reentrant clauses of the erosion example leave the two
same-sign quadrants, with their axes included. -/
theorem same_sign_from_reentrant_pair (u v : ℝ)
    (h₁ : 0 ≤ u ∨ v ≤ 0) (h₂ : u ≤ 0 ∨ 0 ≤ v) :
    (u ≤ 0 ∧ v ≤ 0) ∨ (0 ≤ u ∧ 0 ≤ v) := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · exact Or.inl ⟨hu, hv⟩
  · rcases h₁ with hu' | hv'
    · exact Or.inr ⟨hu', hv⟩
    · exact Or.inl ⟨hu, hv'⟩
  · rcases h₂ with hu' | hv'
    · exact Or.inl ⟨hu', hv⟩
    · exact Or.inr ⟨hu, hv'⟩
  · exact Or.inr ⟨hu, hv⟩

#print axioms no_continuous_lift_of_alternating_heights
#print axioms horizontal_width_survives_tilt
#print axioms middle_translation_near_tight_pair
#print axioms erosion_height_window
#print axioms same_sign_from_reentrant_pair

end OrourkeSofa
