import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A displacement at a lower threshold

Scalar steps of THRESHOLD_GATE.md and ROOF.md. The existence of the contacts,
the geometry of the compulsory pose and the interval covers are separate
arguments.
-/

namespace OrourkeSofa.ThresholdGate

/-- A branch with a nonpositive axial component cannot have negative
pairing. The witness is the maximum allowed by the containing box. -/
theorem pairing (A b s w : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (unit : A^2 + b^2 + s^2 = 1) (witness : 1 ≤ max A 0 + b + s*(1-w)) :
    0 ≤ A + b + s*(1/2-w) := by
  have upper : s ≤ 1 := by
    by_contra! bad
    linarith only [unit, sq_nonneg A, sq_nonneg b, sq_nonneg (s-1), bad]
  rcases le_total 0 A with h | h
  · rw [max_eq_left h] at witness
    linarith only [upper, witness]
  · rw [max_eq_right h] at witness
    have low : 1-s ≤ b := by linarith only [witness, mul_nonneg hs hw]
    have sq := mul_nonneg (sub_nonneg.mpr low) (show 0 ≤ b + (1-s) by
      linarith only [hb, upper])
    have result : -A ≤ 1-s/2 := by
      by_contra! bad
      have m := mul_pos (sub_pos.mpr bad) (show 0 < -A + (1-s/2) by
        linarith only [h, upper])
      linarith only [unit, sq, m, sq_nonneg (1-3*s/2)]
    linarith only [result, witness]

/-- The sign in the cross test uses the U component of the displacement
with the opposite sign to the X component. -/
theorem cross (A B s C G E X y U : ℝ) :
    B*(C*X+G*y-E*U)-G*(A*X+B*y+s*U) =
      -(A*G-B*C)*X + (-B*E-s*G)*U := by
  ring

/-- Eliminate y at the maximizing point of the first branch. -/
theorem first_support (A B s C G E X y U : ℝ)
    (unit : A^2+B^2+s^2=1) (orth : A*C+B*G=s*E) :
    B*((-B*E-s*G)*X+(s*C+A*E)*y+(A*G-B*C)*U) =
      (s*C+A*E)*(A*X+B*y+s*U)-E*X-C*U := by
  linarith only [congrArg (fun z => z*(E*X+C*U)) unit,
    congrArg (fun z => z*(s*X-A*U)) orth]

/-- Eliminate y at the maximizing point of the companion branch. -/
theorem second_support (A B s C G E X y U : ℝ)
    (unit : C^2+G^2+E^2=1) (orth : A*C+B*G=s*E) :
    G*((-B*E-s*G)*X+(s*C+A*E)*y+(A*G-B*C)*U) =
      (s*C+A*E)*(C*X+G*y-E*U)-s*X+A*U := by
  linarith only [congrArg (fun z => z*(s*X-A*U)) unit,
    congrArg (fun z => z*(E*X+C*U)) orth]

/-- The two signs required at distinct support points. -/
theorem support_signs (B G f g f₀ g₀ : ℝ) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (hf : f ≤ f₀) (hh : g ≤ g₀) :
    0 ≤ B*g₀-G*f₀-(B*g-G*f₀) ∧ B*g₀-G*f₀-(B*g₀-G*f) ≤ 0 := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh hb]
  · linarith only [mul_le_mul_of_nonneg_left hf hg]

/-- Bounds for the fiber length after intersecting with a diagonal gate. -/
theorem compressed (actual P L window M m : ℝ) (bound : actual ≤ P)
    (gate : actual ≤ window + max (L-M) 0) :
    actual ≤ min P (m + max (L-M) 0) + max (window-m) 0 := by
  rcases le_total P (m + max (L-M) 0) with h | h
  · rw [min_eq_left h]
    exact bound.trans (le_add_of_nonneg_right (le_max_right _ _))
  · rw [min_eq_right h]
    linarith only [gate, le_max_left (window-m) 0]

/-- A projection of a uniform square has the required squared density bound. -/
theorem density (c d : ℝ) (hc : 2/3 ≤ c) (hd : 0 ≤ d) (unit : c^2+d^2=1) :
    3*c*(1-c) ≤ d := by
  have u : c ≤ 1 := by
    linarith only [unit, sq_nonneg d, sq_nonneg (c-1)]
  have h : 9*c^2*(1-c) ≤ 4/3 := by
    linarith only [mul_nonneg (sq_nonneg (3*c-2)) (show 0 ≤ c+1/3 by linarith)]
  by_contra! bad
  have prod := mul_pos (sub_pos.mpr bad) (show 0 < 3*c*(1-c)+d by
    linarith only [hd, bad])
  linarith only [unit, prod, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr u),
    mul_nonneg (show 0 ≤ c+1-4/3 by linarith) (sub_nonneg.mpr u)]

/-- The slab is perpendicular to the two rescaled bending directions. -/
theorem normal (R S d e K c : ℝ) (ht : 0 < R+S)
    (hk : K*(R+S) = d*S+R*e) (hc : c*(R+S) = e-d) :
    K-R*c=d ∧ K+S*c=e := by
  constructor
  · apply mul_right_cancel₀ ht.ne'
    linarith only [hk, congrArg (fun z => R*z) hc]
  · apply mul_right_cancel₀ ht.ne'
    linarith only [hk, congrArg (fun z => S*z) hc]

/-- Coefficients of the slab restricted to the two inner planes. -/
theorem restricted (R S d e K c : ℝ) (orth : R*S=1+d*e)
    (hk : K*(R+S) = d*S+R*e) (hc : c*(R+S) = e-d) :
    (K*R+c)*(R+S)=e*(1+R^2+d^2) ∧
    (c-K*S)*(R+S) = -d*(1+S^2+e^2) := by
  constructor
  · linarith only [hc, congrArg (fun z => d*z) orth, congrArg (fun z => R*z) hk]
  · linarith only [hc, congrArg (fun z => e*z) orth, congrArg (fun z => S*z) hk]

/-- The cross product has the product of the lengths of the two normals. -/
theorem length (R S d e : ℝ) (orth : R*S=1+d*e) :
    (e-d)^2+(d*S+R*e)^2+(R+S)^2=(1+R^2+d^2)*(1+S^2+e^2) := by
  linarith only [congrArg (fun z => (z-(1+d*e))^2) orth]

/-- At the low witness the total cost of the three displacements is bounded. -/
theorem cost (S e w X y U Q : ℝ) (touch : Q ≤ -y-S*X+e*(U-w)) :
    S*X+e*(1-U)+(y+1) ≤ 1+e*(1-w)-Q := by
  linarith only [touch]

/-- A nonnegative slope bound at the low outer point gives an upper
bound on the height in the backward arm. -/
theorem outer (S e w K y U : ℝ) (he : 0 ≤ e)
    (tilt : U-w ≤ -K*y) (arm : y+S ≤ e*(U-w)) :
    (1+e*K)*y ≤ -S := by
  linarith only [arm, mul_le_mul_of_nonneg_left tilt he]

/-- The form on the left is centered with its true coefficient. A
midpoint bound may first use the uncentered coordinate. The correction
uses half the radius in addition to half the midpoint. -/
theorem centering (x x₀ X r : ℝ) (hx : x₀-r ≤ x) (hu : x ≤ x₀+r)
    (lo : 0 ≤ X) (hi : X ≤ 1) :
    x₀*X - (x₀+r)/2 ≤ x*(X-1/2) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hx) lo,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)]

/-- All eight scores use the same centering allowance. -/
theorem score (x u x₀ u₀ X U r s h y m pay : ℝ)
    (hx : x₀-r ≤ x) (hu : x ≤ x₀+r) (lx : 0 ≤ X) (ux : X ≤ 1)
    (hv : u₀-s ≤ u) (hw : u ≤ u₀+s) (lv : 0 ≤ U) (uv : U ≤ 1)
    (raw : m ≤ x₀*X + u₀*U + h*y)
    (price : (x₀+u₀)/2 + (r+s)/2 ≤ pay) :
    m - pay ≤ x*(X-1/2) + u*(U-1/2) + h*y := by
  linarith only [centering x x₀ X r hx hu lx ux, centering u u₀ U s hv hw lv uv,
    raw, price]

#print axioms pairing
#print axioms cross
#print axioms first_support
#print axioms second_support
#print axioms support_signs
#print axioms compressed
#print axioms density
#print axioms normal
#print axioms restricted
#print axioms length
#print axioms cost
#print axioms outer
#print axioms centering
#print axioms score

end OrourkeSofa.ThresholdGate
