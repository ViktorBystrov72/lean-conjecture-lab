module

public import ConjectureLab.PackingEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Auxiliary checks for the wall arguments in the 18-square verification.
These are implications about real quantities. They do not certify the
C++ enclosures or the ownership and partition steps.
-/

@[expose] public section
namespace ConjectureLab.Pack18.Wall
open ConjectureLab.PackingEndpoint

/-- A vertical probe at horizontal offset d reaches every transverse
    coordinate v, staying strictly away from the other two edges. -/
theorem vertical_chord {c s d v : ℝ} (hc : 0 < c) (unit : c^2 + s^2 = 1)
    (probe : |d| < (c - |s|)/2) (level : |v| ≤ 1/2) :
    ∃ u : ℝ, |u| < 1/2 ∧ c*u - s*v = d ∧ s*u + c*v = d*s/c + v/c := by
  refine ⟨(d + s*v)/c, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    have h : |d + s*v| ≤ |d| + |s| *(1/2) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left level (abs_nonneg s)) _
    linarith only [probe,h]
  · field_simp
    ring
  · field_simp
    linear_combination v * unit

/-- The distance between the two face intersections is 1/c ≥ 1.
    Their midpoint differs from the centre ordinate by d*s/c. -/
theorem chord_bounds {c s d : ℝ} (hc : 0 < c) (unit : c^2 + s^2 = 1)
    (probe : |d| < (c - |s|)/2) :
    1 ≤ (d*s/c + (1/2)/c) - (d*s/c + (-1/2)/c) ∧ |d*s/c| ≤ |s|/(2*c) := by
  have c1 : c ≤ 1 := by nlinarith only [unit, sq_nonneg s, sq_nonneg (c-1)]
  constructor
  · calc
      (1:ℝ) ≤ 1/c := (le_div_iff₀ hc).mpr (by linarith only [c1])
      _ = _ := by ring
  · have hd : |d| ≤ 1/2 := by linarith only [probe,c1,abs_nonneg s]
    rw [abs_div, abs_of_pos hc, abs_mul]
    calc
      _ ≤ (1/2)*|s|/c := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) hc.le
      _ = _ := by ring

/-- Transfer from the upper end of the probe to the upper right vertex. -/
theorem tip_level {x y ξ c s : ℝ} (hc : 0 < c) (unit : c^2 + s^2 = 1) :
    y + (c+s)/2 - (x + (c-s)/2 - ξ)*s/c =
      y + (ξ-x)*s/c + (1/2)/c := by
  field_simp
  linear_combination unit

/-- Project the single-probe wall inequality for all three possible tilt signs.
    Here d is the horizontal distance P.x − ξ and t is b/a. -/
theorem single_probe_normalized {c s t r R d : ℝ}
    (hc : 0 < c) (unit : c^2 + s^2 = 1)
    (hr : 0 < r) (low : r ≤ t) (high : t ≤ R)
    (pos : 0 < s → s / ((1+c)*r) ≤ d)
    (neg : s < 0 → d ≤ c*(1+s/(1+c))/R) :
    1 ≤ c + max 0 (-s) + t * (d*s/c) := by
  have ht : 0 < t := hr.trans_le low
  have hR := ht.trans_le high
  have hp : 0 < 1+c := by linarith only [hc]
  have sq : s^2/(1+c) = 1-c := by
    apply (div_eq_iff hp.ne').mpr
    nlinarith only [unit]
  rcases lt_trichotomy 0 s with hs | hs | hs
  · rw [max_eq_left (by linarith only [hs] : -s ≤ 0)]
    have hd := (div_le_iff₀ (mul_pos hp hr)).mp (pos hs)
    have d0 : 0 ≤ d := (div_pos hs (mul_pos hp hr)).le.trans (pos hs)
    have c1 : c ≤ 1 := by nlinarith only [unit, sq_nonneg s, sq_nonneg (c-1)]
    have step : s/(1+c) ≤ t*d := by
      apply (div_le_iff₀ hp).mpr
      have dr : d*r ≤ d*t := mul_le_mul_of_nonneg_left low d0
      linarith only [hd, mul_le_mul_of_nonneg_right dr hp.le]
    have gain : 1 - c ≤ t * (d*s/c) := by
      calc
        1-c = s/(1+c)*s := by rw [← sq]; ring
        _ ≤ (t*d)*s := mul_le_mul_of_nonneg_right step hs.le
        _ ≤ ((t*d)*s)/c := (le_div_iff₀ hc).mpr
          (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ht.le d0) hs.le) c1)
        _ = _ := by ring
    linarith only [gain]
  · subst s
    have h1 : c = 1 := by nlinarith only [unit, hc]
    simp [h1]
  · rw [max_eq_right (by linarith only [hs] : 0 ≤ -s)]
    have hn := (le_div_iff₀ hR).mp (neg hs)
    have step : t*d ≤ c * (1+s/(1+c)) := by
      rcases le_total 0 d with hd | hd
      · exact (mul_le_mul_of_nonneg_right high hd).trans (by rwa [mul_comm])
      · have nonneg : 0 ≤ 1+s/(1+c) := by
          have bound : -1 ≤ s := by nlinarith only [unit,sq_nonneg c,sq_nonneg (s+1)]
          have : -1 ≤ s/(1+c) := (le_div_iff₀ hp).mpr (by linarith only [bound,hc])
          linarith only [this]
        exact (mul_nonpos_of_nonneg_of_nonpos ht.le hd).trans (mul_nonneg hc.le nonneg)
    have gain : s + (1-c) ≤ t * (d*s/c) := by
      calc
        s + (1-c) = ((c*(1+s/(1+c)))*s)/c := by
          rw [← sq]
          field_simp
        _ ≤ ((t*d)*s)/c := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_right step hs.le) hc.le
        _ = _ := by ring
    linarith only [gain]

/-- Absolute coordinates are measured against the actual lower walls. -/
theorem row_support {a b c s x y wx wy ξ r R n : ℝ}
    (ha : 0 < a) (hc : 0 < c) (unit : c^2 + s^2 = 1)
    (hr : 0 < r) (low : r ≤ b/a) (high : b/a ≤ R)
    (pos : 0 < s → s / ((1+c)*r) ≤ x-ξ)
    (neg : s < 0 → x-ξ ≤ c*(1+s/(1+c))/R)
    (wall : wx + c + max 0 (-s) ≤ x)
    (row : wy + n + (x-ξ)*s/c ≤ y) :
    a*(wx + 1) + b*(wy + n) ≤ a*x + b*y := by
  have hb : 0 < b := (div_pos_iff_of_pos_right ha).mp (hr.trans_le low)
  have t := single_probe_normalized hc unit hr low high pos neg
  have gain := mul_le_mul_of_nonneg_left t ha.le
  rw [mul_add, ← mul_assoc a (b/a), mul_div_cancel₀ b ha.ne'] at gain
  linarith only [gain, mul_le_mul_of_nonneg_left wall ha.le, mul_le_mul_of_nonneg_left row hb.le]

/-- Combine opposite wall rows of sizes three and two. -/
theorem rows_give_bound {a b px py qx qy wx wy L : ℝ}
    (unit : a*a + b*b = 1) (large : 4 < L)
    (near : a*(wx+1) + b*(wy+3) ≤ a*px + b*py)
    (far : a*2 + b ≤ a*(wx+L-qx) + b*(wy+L-qy))
    (bridge : 2 ≤ a*(qx-px) + b*(qy-py)) :
    (7 + Real.sqrt 7)/2 ≤ L := by
  apply side_from_support (a,b) unit large
  dsimp
  linarith only [near,far,bridge]

end ConjectureLab.Pack18.Wall
