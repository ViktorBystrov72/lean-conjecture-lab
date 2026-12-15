import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Cutting only the full copy of a label

Scalar steps in SWITCH_SECTION.md and the plane argument in FREE_SECTOR.md.
The geometric constructions and the passage to limits are separate.
-/

namespace OrourkeSofa.SwitchSection

/-- An end cut lets a point reuse its height alternative on a new frame. -/
theorem trimmed (y m j u v e : ℝ) (old : y ≤ 1 + 2*e)
    (cut : 4*e ≤ m) (hi : u ≤ y + e + j) (lo : m - e + j ≤ v) :
    u-v ≤ 1 := by linarith

/-- In either chart the other tilt contributes the same term twice. -/
theorem end_rate (d k x h η : ℝ) (px : 0 ≤ x) (pe : 0 < η)
    (rise : η ≤ (d*x + h) - (k*x + h)) :
    k < d ∧ 0 < x := by
  constructor
  · by_contra! a
    linarith only [mul_le_mul_of_nonneg_right a px, rise, pe]
  · by_contra! a
    rw [le_antisymm a px, mul_zero, mul_zero] at rise
    linarith

/-- The obstructing outer point is strictly lower than the threshold.
The signed difference in the other transverse coordinate is z. -/
theorem low (y z k d f η : ℝ) (pe : 0 < η) (step : k ≤ d)
    (finish : d ≤ f) (full : f*(y-1)+z ≤ 0) (bad : η ≤ d*(y-1)+z) :
    y < 1 ∧ η ≤ k*(y-1)+z := by
  have ly : y < 1 := by
    by_contra! a
    linarith only [bad, pe, full, mul_le_mul_of_nonneg_right finish (sub_nonneg.mpr a)]
  have cmp := mul_le_mul_of_nonpos_right step (sub_nonpos.mpr ly.le)
  exact ⟨ly, by linarith only [bad, cmp]⟩

/-- Every full first-order completion has larger tilt. -/
theorem larger (y z k d : ℝ) (ly : y < 1) (bad : 0 < k*(y-1)+z)
    (full : d*(y-1)+z ≤ 0) : k < d := by
  by_contra! a
  linarith only [bad, full, mul_le_mul_of_nonpos_right a (sub_nonpos.mpr ly.le)]

/-- A strictly high point remains separated from the threshold. -/
theorem high_gap (y z z₀ k d h : ℝ) (hy : 1 ≤ y)
    (step : k ≤ d) (good : h ≤ k*y+z) :
    h-(k+z₀) ≤ (d*y+z)-(d+z₀) := by
  linarith only [good, mul_nonneg (sub_nonneg.mpr step) (sub_nonneg.mpr hy)]

/-- Opposite approaches with high straddling fix the slope. -/
theorem opposite (d e u v x z : ℝ) (up : 0 < u) (down : v < 0)
    (hu : d*u+x ≤ 0) (hv : d*v+z ≤ 0)
    (ku : e*u-x ≤ 0) (kv : e*v-z ≤ 0) : e = -d := by
  rcases lt_trichotomy (d+e) 0 with a|a|a
  · linarith only [hv, kv, mul_pos_of_neg_of_neg a down]
  · linarith
  · linarith only [hu, ku, mul_pos a up]

/-- A full approach and the opposite high inequality exclude a gap. -/
theorem incompatible (d e o y z z₀ : ℝ) (fixed : e = -d)
    (active : o ≤ d+z₀) (other : -o ≤ e*y-z)
    (gap : d+z₀ < d*y+z) : False := by
  rw [fixed, neg_mul] at other
  linarith

/-- A direction testing the sum of two projected differences
must annihilate both. -/
theorem common (a b c d u v : ℝ) (one : u*a+v*b ≤ 0)
    (two : u*c+v*d ≤ 0) (sum : 0 ≤ u*(a+c)+v*(b+d)) :
    u*a+v*b = 0 ∧ u*c+v*d = 0 := by
  constructor <;> linarith

/-- Such a nonzero direction forces collinearity. -/
theorem collinear (a b c d u v : ℝ) (ne : u ≠ 0 ∨ v ≠ 0)
    (one : u*a+v*b = 0) (two : u*c+v*d = 0) :
    a*d-b*c = 0 := by
  rcases ne with hu|hv
  · have e : u*(a*d-b*c) = 0 := by
      linarith only [congrArg (fun z => z*d) one, congrArg (fun z => z*b) two]
    exact (mul_eq_zero.mp e).resolve_left hu
  · have e : v*(a*d-b*c) = 0 := by
      linarith only [congrArg (fun z => z*a) two, congrArg (fun z => z*c) one]
    exact (mul_eq_zero.mp e).resolve_left hv

#print axioms trimmed
#print axioms end_rate
#print axioms low
#print axioms larger
#print axioms high_gap
#print axioms opposite
#print axioms incompatible
#print axioms common
#print axioms collinear

end OrourkeSofa.SwitchSection
