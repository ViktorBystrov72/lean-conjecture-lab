import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous adjustments of both transverse rows

These are the linearized equations in the original switch frame.
For an outer-minus-inner difference, the second row chart has
Y = H - y, so the height argument for that chart is the negative
of the physical y difference. See END_CORRECTION.md.
-/

namespace OrourkeSofa.EndCorrection

/-- Velocities in c, t, a, respectively. At the origin v' = t'. -/
structure Velocity where
  c : ℝ
  t : ℝ
  a : ℝ

def xRate (w : Velocity) (dy dz : ℝ) := w.c * dy + w.t * dz
def zRate (w : Velocity) (dx dy : ℝ) := w.t * dx - w.a * dy
def yRate (w : Velocity) (dx dz : ℝ) := -w.c * dx - w.a * dz

/-- The derivatives at zero give a skew-symmetric linear map.
The minus sign on zRate changes the outward normal back to the z row. -/
theorem skew (w : Velocity) (x y z : ℝ) :
    x * xRate w y z + y * yRate w x z - z * zRate w x y = 0 := by
  unfold xRate yRate zRate
  ring

/-- Correct the height derivative while preserving the first line
to first order. L controls the opposite row independently. -/
noncomputable def correction (k c L : ℝ) : Velocity := ⟨c, -c/k, -L⟩

theorem first (k c L h : ℝ) (hk : k ≠ 0) :
    xRate (correction k c L) h (k*h) = 0 := by
  simp only [xRate, correction]
  field_simp
  ring

theorem second (k l c L h : ℝ) (hh : 0 < h)
    (large : l * (-c/k) < L) :
    zRate (correction k c L) (l*h) (-h) < 0 := by
  simp only [zRate, correction]
  nlinarith only [mul_lt_mul_of_pos_right large hh]

/-- At the upper corner the physical difference top minus gate is
(-l, 1, 0). The original c speed lies in [-M,M]. -/
theorem corner (l u c M L : ℝ) (bound : |u| ≤ M)
    (strong : c*l < -(M*|l|)) :
    yRate ⟨u+c, 0, -L⟩ (-l) 0 < 0 := by
  have v := mul_le_mul_of_nonneg_right bound (abs_nonneg l)
  rw [← abs_mul] at v
  simp only [yRate]
  nlinarith only [strong, (abs_le.mp v).2]

#print axioms skew
#print axioms first
#print axioms second
#print axioms corner

end OrourkeSofa.EndCorrection
