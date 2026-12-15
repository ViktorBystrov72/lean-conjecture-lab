import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Bounds from the bottom witness in the moving frame

Finite comparisons in FLAT_EXTREME.md. The choice of a sequence,
contact convergence and the use of projected measures are separate.
-/

namespace OrourkeSofa.FlatExtreme
open SwitchTorque

/-- Nonnegative old height makes the bottom comparison one-sided.
The product k*v need not be positive. -/
theorem bottom (k v nu x Y Z A B : ℝ) (height : 0 ≤ Y)
    (minimum : nu*x + Y + Z ≤ 0) (tilt : (k*v-nu)*x ≤ A)
    (vertical : -Z ≤ B) : k*v*x ≤ A+B := by
  linarith only [height, minimum, tilt, vertical]

/-- Divide by the square of the signed slope, including on the negative side. -/
theorem signed_bound (k v x E : ℝ) (hv : v ≠ 0)
    (h : k*v*x ≤ E*v^2) : k*x/v ≤ E := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hv)
  rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hv]
  linarith only [h]

/-- The lower component enters the second projection with plus sign.
The remainder is exactly the defect in the first contact line equation. -/
theorem projection (X Z L : V) (k : ℝ) (eq : moment X Z L 0 = 0) :
    Z.1 = k*L.1 - (X.2.2-k*X.2.1) := by
  obtain ⟨_,a,b⟩ := components X Z L 0 eq
  simp only [Prod.fst_zero] at b
  rw [show L.1 = -X.2.1 by linarith only [b]]
  linarith only [a]

/-- Upper bound on the normalized support value from the projected contact. -/
theorem squeeze (p Q b H D R E : ℝ)
    (face : p-E ≤ Q) (coordinate : Q ≤ 1+H+D+R)
    (height : H ≤ -b+E) (lower : D ≤ E) (err : R ≤ E) :
    p+b ≤ 1+4*E := by
  linarith only [face, coordinate, height, lower, err]

/-- A small negative part and small signed mean control the absolute moment. -/
theorem absolute_moment (u n a E : ℝ) (signed : u ≤ E)
    (negative : n ≤ E) (decomp : a = u+2*n) : a ≤ 3*E := by
  linarith only [signed, negative, decomp]

/-- The weaker projected area bound still gives a contradiction. -/
theorem cancel (T B W P m C D : ℝ) (ht : 0 < T) (hb : 0 < B)
    (hc : 0 ≤ C) (area : T*B ≤ C*T*W) (height : W ≤ D*P*m*B) :
    1 ≤ C*D*P*m := by
  apply le_of_mul_le_mul_right _ (mul_pos ht hb)
  linarith only [area, mul_le_mul_of_nonneg_left height (mul_nonneg hc ht.le)]

#print axioms bottom
#print axioms signed_bound
#print axioms projection
#print axioms squeeze
#print axioms absolute_moment
#print axioms cancel

end OrourkeSofa.FlatExtreme
